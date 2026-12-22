/-
  Kernel-checked properties of `ProtectedTransfer.payoutStep`, the function every payout of the
  program goes through, as lean-svm runs it (`SolanaM` over `SvmState`). Feasibility sketch only.
-/
import ProtectedTransfer.Program
import ProtectedTransfer.Token

namespace ProtectedTransfer.Verify

open LeanSVM

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; cases h

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · simp only [hc, ite_true, SolanaM.pure] at h
    cases h; exact ⟨hc, rfl⟩
  · simp only [hc] at h
    cases h

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState}
    (h : (pure a : SolanaM α) s = .ok b s') : a = b ∧ s' = s := by
  simp only [Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem fail_not_ok {α : Type} {c : UInt64} {b : α} {s s' : SvmState}
    (h : (SolanaM.fail c : SolanaM α) s = .ok b s') : False := by
  simp [SolanaM.fail] at h

theorem checkedAdd64_ok {a b c : UInt64} {s s' : SvmState}
    (h : checkedAdd64 a b s = .ok c s') : c = a + b ∧ a ≤ a + b ∧ s' = s := by
  unfold checkedAdd64 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hge, rfl⟩ := require_ok h1
  obtain ⟨he, rfl⟩ := pure_ok h2
  exact ⟨he.symm, by simpa using hge, rfl⟩

/-- Unfolds a successful `payoutStep` into its three cases. -/
theorem payoutStep_ok {op : UInt8} {ok : Bool} {now rel amt lam r sd : UInt64} {s s' : SvmState}
    (h : payoutStep op ok now rel amt lam s = .ok (r, sd) s') :
    amt ≤ lam ∧ s' = s ∧
    ((op = opCancel ∧ ok = true ∧ now < rel ∧ r = 0 ∧ sd = lam) ∨
     (op ≠ opCancel ∧ op = opRelease ∧ rel ≤ now ∧ r = amt ∧ sd = lam - amt) ∨
     (op ≠ opCancel ∧ op ≠ opRelease ∧ op = opReclaim ∧ ok = true ∧
        rel ≤ rel + reclaimDelay ∧ rel + reclaimDelay ≤ now ∧ r = 0 ∧ sd = lam)) := by
  unfold payoutStep at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hamt, rfl⟩ := require_ok h1
  have hamt' : amt ≤ lam := by simpa using hamt
  by_cases hc : op = opCancel
  · simp only [hc, beq_self_eq_true, ite_true] at h2
    obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨hok, rfl⟩ := require_ok h3
    obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨hlt, rfl⟩ := require_ok h5
    obtain ⟨he, rfl⟩ := pure_ok h6
    simp only [Prod.mk.injEq] at he
    exact ⟨hamt', rfl, Or.inl ⟨hc, hok, by simpa using hlt, he.1.symm, he.2.symm⟩⟩
  · have hne : (op == opCancel) = false := by simpa using hc
    simp only [hne, Bool.false_eq_true, ite_false] at h2
    by_cases hr : op = opRelease
    · simp only [hr, beq_self_eq_true, ite_true] at h2
      obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨hge, rfl⟩ := require_ok h3
      obtain ⟨he, rfl⟩ := pure_ok h4
      simp only [Prod.mk.injEq] at he
      exact ⟨hamt', rfl, Or.inr (Or.inl ⟨hc, hr, by simpa using hge, he.1.symm, he.2.symm⟩)⟩
    · have hne2 : (op == opRelease) = false := by simpa using hr
      simp only [hne2, Bool.false_eq_true, ite_false] at h2
      by_cases hq : op = opReclaim
      · simp only [hq, beq_self_eq_true, ite_true] at h2
        obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
        obtain ⟨hok, rfl⟩ := require_ok h3
        obtain ⟨ra, s3, h5, h6⟩ := bind_ok h4
        obtain ⟨hra, hnov, rfl⟩ := checkedAdd64_ok h5
        obtain ⟨_, s4, h7, h8⟩ := bind_ok h6
        obtain ⟨hge, rfl⟩ := require_ok h7
        obtain ⟨he, rfl⟩ := pure_ok h8
        simp only [Prod.mk.injEq] at he
        subst hra
        exact ⟨hamt', rfl, Or.inr (Or.inr ⟨hc, hr, hq, hok, hnov, by simpa using hge, he.1.symm, he.2.symm⟩)⟩
      · have hne3 : (op == opReclaim) = false := by simpa using hq
        simp only [hne3, Bool.false_eq_true, ite_false] at h2
        exact (fail_not_ok h2).elim

/-- **Only the sender can cancel**: a cancel succeeds only if the sender's key matched AND it signed,
    and only before the timer ends. "The sender" is the key recorded in the vault at create. For a token
    vault created by a delegate (op 4) that key is the owner of the tokens, not the delegate that signed
    the create (see `recordSender_records_owner` below). -/
theorem cancel_requires_sender {ok : Bool} {now rel amt lam : UInt64} {p : UInt64 × UInt64}
    {s s' : SvmState} (h : payoutStep opCancel ok now rel amt lam s = .ok p s') :
    ok = true ∧ now < rel := by
  obtain ⟨r, sd⟩ := p
  obtain ⟨_, _, hc | hc | hc⟩ := payoutStep_ok h
  · exact ⟨hc.2.1, hc.2.2.1⟩
  · exact absurd rfl hc.1
  · exact absurd rfl hc.1

/-- A cancel pays the recipient nothing and returns the whole vault to the sender. -/
theorem cancel_pays_only_sender {ok : Bool} {now rel amt lam r sd : UInt64} {s s' : SvmState}
    (h : payoutStep opCancel ok now rel amt lam s = .ok (r, sd) s') : r = 0 ∧ sd = lam := by
  obtain ⟨_, _, hc | hc | hc⟩ := payoutStep_ok h
  · exact ⟨hc.2.2.2.1, hc.2.2.2.2⟩
  · exact absurd rfl hc.1
  · exact absurd rfl hc.1

/-- A release needs no signature but only works once the timer has ended, and pays exactly
    `amount` to the recipient. -/
theorem release_after_timer {ok : Bool} {now rel amt lam r sd : UInt64} {s s' : SvmState}
    (h : payoutStep opRelease ok now rel amt lam s = .ok (r, sd) s') : rel ≤ now ∧ r = amt := by
  obtain ⟨_, _, hc | hc | hc⟩ := payoutStep_ok h
  · exact absurd hc.1 (by decide)
  · exact ⟨hc.2.2.1, hc.2.2.2.1⟩
  · exact absurd rfl hc.2.1

/-- **Funds go only to sender or recipient**: whatever the instruction, a successful payout splits the
    vault's lamports exactly into (to recipient, to sender), nothing is created or sent elsewhere,
    and no state is touched. -/
theorem payout_conserves {op : UInt8} {ok : Bool} {now rel amt lam r sd : UInt64} {s s' : SvmState}
    (h : payoutStep op ok now rel amt lam s = .ok (r, sd) s') :
    r.toNat + sd.toNat = lam.toNat ∧ s' = s := by
  obtain ⟨hle, hs, hc | hc | hc⟩ := payoutStep_ok h
  · obtain ⟨_, _, _, rfl, rfl⟩ := hc
    exact ⟨by simp, hs⟩
  · obtain ⟨_, _, _, rfl, rfl⟩ := hc
    refine ⟨?_, hs⟩
    have := UInt64.le_iff_toNat_le.mp hle
    rw [UInt64.toNat_sub_of_le _ _ hle]
    omega
  · obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := hc
    exact ⟨by simp, hs⟩

/-- After a successful payout the vault is fully drained: paying out `r` and then `sd` leaves
    exactly zero (no underflow on either step). This is the precondition SPL Token's `CloseAccount`
    needs, so the token program's close cannot fail on a non-empty vault after settle. -/
theorem payout_drains_vault {op : UInt8} {ok : Bool} {now rel amt lam r sd : UInt64} {s s' : SvmState}
    (h : payoutStep op ok now rel amt lam s = .ok (r, sd) s') :
    r ≤ lam ∧ sd ≤ lam - r ∧ lam - r - sd = 0 := by
  obtain ⟨hc, _⟩ := payout_conserves h
  have h1 : r ≤ lam := UInt64.le_iff_toNat_le.mpr (by omega)
  have h2 : sd ≤ lam - r := UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ h1]; omega)
  refine ⟨h1, h2, ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ h2, UInt64.toNat_sub_of_le _ _ h1]
  simp; omega

/-- No fourth instruction can move funds: only cancel, release or reclaim. -/
theorem only_cancel_release_or_reclaim {op : UInt8} {ok : Bool} {now rel amt lam r sd : UInt64}
    {s s' : SvmState} (h : payoutStep op ok now rel amt lam s = .ok (r, sd) s') :
    op = opCancel ∨ op = opRelease ∨ op = opReclaim := by
  obtain ⟨_, _, hc | hc | hc⟩ := payoutStep_ok h
  · exact Or.inl hc.1
  · exact Or.inr (Or.inl hc.2.1)
  · exact Or.inr (Or.inr hc.2.2.1)

/-- `reclaimDelay` is exactly 7 days in seconds. -/
theorem reclaimDelay_eq : reclaimDelay = 604800 := by decide

/-- The on-chain SOL minimum is at least the legacy 0-byte rent-exempt minimum (128 × 6,960 = 890,880
    lamports), the highest rate observed; current mainnet/devnet rates are lower. -/
theorem minAmount_ge_legacy_rent_exempt_zero : (890880 : UInt64) ≤ minAmount ∧ 128 * 6960 = 890880 := by decide

/-- **Reclaim needs the sender and the 7-day grace period**: a successful reclaim means the caller
    matched the stored sender and signed, and `now ≥ releaseAt + 7 days` computed without overflow
    (stated over ℕ, so a wrapped sum can never satisfy it). -/
theorem reclaim_requires_sender_and_delay {ok : Bool} {now rel amt lam : UInt64} {p : UInt64 × UInt64}
    {s s' : SvmState} (h : payoutStep opReclaim ok now rel amt lam s = .ok p s') :
    ok = true ∧ rel.toNat + 604800 ≤ now.toNat := by
  obtain ⟨r, sd⟩ := p
  obtain ⟨_, _, hc | hc | hc⟩ := payoutStep_ok h
  · exact absurd hc.1 (by decide)
  · exact absurd hc.2.1 (by decide)
  · obtain ⟨_, _, _, hok, hnov, hge, _, _⟩ := hc
    refine ⟨hok, ?_⟩
    have h1 := UInt64.le_iff_toNat_le.mp hnov
    have h2 := UInt64.le_iff_toNat_le.mp hge
    have hd : reclaimDelay.toNat = 604800 := by decide
    rw [UInt64.toNat_add] at h1 h2
    rw [hd] at h1 h2
    have hlt : rel.toNat < 2 ^ 64 := rel.toNat_lt
    have hmod : (rel.toNat + 604800) % 2 ^ 64 = rel.toNat + 604800 := by
      rcases Nat.lt_or_ge (rel.toNat + 604800) (2 ^ 64) with hl | hg
      · exact Nat.mod_eq_of_lt hl
      · have : (rel.toNat + 604800) % 2 ^ 64 = rel.toNat + 604800 - 2 ^ 64 := by
          rw [Nat.mod_eq_sub_mod hg, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hmod] at h2
    exact h2

/-- A reclaim pays the recipient nothing and the sender the whole vault. -/
theorem reclaim_pays_only_sender {ok : Bool} {now rel amt lam r sd : UInt64} {s s' : SvmState}
    (h : payoutStep opReclaim ok now rel amt lam s = .ok (r, sd) s') : r = 0 ∧ sd = lam := by
  obtain ⟨_, _, hc | hc | hc⟩ := payoutStep_ok h
  · exact absurd hc.1 (by decide)
  · exact absurd hc.2.1 (by decide)
  · exact ⟨hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2⟩

/-- Reclaim before `releaseAt + 7 days` is rejected, whatever else holds. -/
theorem reclaim_before_delay_rejected {ok : Bool} {now rel amt lam : UInt64} {p : UInt64 × UInt64}
    {s s' : SvmState} (hearly : now.toNat < rel.toNat + 604800) :
    payoutStep opReclaim ok now rel amt lam s ≠ .ok p s' := by
  intro h
  have := (reclaim_requires_sender_and_delay h).2
  omega

/-- A non-sender (or a sender who did not sign: `ok = false`) can never reclaim. -/
theorem reclaim_non_sender_rejected {now rel amt lam : UInt64} {p : UInt64 × UInt64} {s s' : SvmState} :
    payoutStep opReclaim false now rel amt lam s ≠ .ok p s' := by
  intro h
  have := (reclaim_requires_sender_and_delay h).1
  cases this

/-- Likewise a non-sender can never cancel. -/
theorem cancel_non_sender_rejected {now rel amt lam : UInt64} {p : UInt64 × UInt64} {s s' : SvmState} :
    payoutStep opCancel false now rel amt lam s ≠ .ok p s' := by
  intro h
  have := (cancel_requires_sender h).1
  cases this

/-! ### Create: which key is recorded as the sender

  Both creates of the token vault end with `Token.recordSender d ownerKey`. Op 0 passes the key of the
  signing sender. Op 4 (CreateDelegated) passes the key of the owner account, which does not sign; the
  signing delegate's key is not written to the state at all. The statements below are about that
  recording step in the lean-svm memory model. They assume what the Solana input layout gives: the
  state data and the owner key are two 32-byte ranges that do not overlap and do not wrap around. -/

/-! The memory facts below are proved here from the definitions of `readU64` and `writeU64`, by arithmetic
  on the byte values, so that the statements about create rest on the same three standard axioms as the
  payout rules. -/

private theorem add_toNat (a k : UInt64) (h : a.toNat + k.toNat < 2 ^ 64) :
    (a + k).toNat = a.toNat + k.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem or_shift (x y i : Nat) (hx : x < 2 ^ i) : x ||| (y <<< i) = x + y * 2 ^ i := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

private theorem b8 (x : UInt8) : x.toNat < 256 := x.toNat_lt

/-- A 32-bit little-endian read as a number. -/
private theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat = (s.mem a).toNat + (s.mem (a + 1)).toNat * 2 ^ 8 + (s.mem (a + 2)).toNat * 2 ^ 16
      + (s.mem (a + 3)).toNat * 2 ^ 24 := by
  have h0 := b8 (s.mem a); have h1 := b8 (s.mem (a + 1)); have h2 := b8 (s.mem (a + 2)); have h3 := b8 (s.mem (a + 3))
  unfold SvmState.readU32
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
  have e1 : (s.mem (a + 1)).toNat <<< (UInt32.toNat 8 % 32) % 2 ^ 32 = (s.mem (a + 1)).toNat <<< 8 := by
    have : UInt32.toNat 8 % 32 = 8 := rfl
    rw [this, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (s.mem (a + 2)).toNat <<< (UInt32.toNat 16 % 32) % 2 ^ 32 = (s.mem (a + 2)).toNat <<< 16 := by
    have : UInt32.toNat 16 % 32 = 16 := rfl
    rw [this, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : (s.mem (a + 3)).toNat <<< (UInt32.toNat 24 % 32) % 2 ^ 32 = (s.mem (a + 3)).toNat <<< 24 := by
    have : UInt32.toNat 24 % 32 = 24 := rfl
    rw [this, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, e3, or_shift _ _ 8 (by omega), or_shift _ _ 16 (by omega), or_shift _ _ 24 (by omega)]

private theorem readU64_toNat (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat = (s.readU32 a).toNat + (s.readU32 (a + 4)).toNat * 2 ^ 32 := by
  have h0 := (s.readU32 a).toNat_lt; have h1 := (s.readU32 (a + 4)).toNat_lt
  unfold SvmState.readU64
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
  have e1 : (s.readU32 (a + 4)).toNat <<< (UInt64.toNat 32 % 64) % 2 ^ 64 = (s.readU32 (a + 4)).toNat <<< 32 := by
    have : UInt64.toNat 32 % 64 = 32 := rfl
    rw [this, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  rw [e1, or_shift _ _ 32 (by omega)]

private theorem beq_addr (x y : UInt64) (n : Nat) (hy : y.toNat = n) : (x == y) = decide (x.toNat = n) := by
  subst hy
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (UInt64.toNat_inj.mp e)
    simp [h, this]

/-- Memory after a 64-bit little-endian write, byte by byte. -/
private theorem mem_writeU64 (s : SvmState) (a v x : UInt64) (ha : a.toNat + 8 < 2 ^ 64) :
    ((s.writeU64 a v).mem x).toNat =
      if x.toNat = a.toNat + 7 then v.toNat / 2 ^ 56 % 256
      else if x.toNat = a.toNat + 6 then v.toNat / 2 ^ 48 % 256
      else if x.toNat = a.toNat + 5 then v.toNat / 2 ^ 40 % 256
      else if x.toNat = a.toNat + 4 then v.toNat / 2 ^ 32 % 256
      else if x.toNat = a.toNat + 3 then v.toNat / 2 ^ 24 % 256
      else if x.toNat = a.toNat + 2 then v.toNat / 2 ^ 16 % 256
      else if x.toNat = a.toNat + 1 then v.toNat / 2 ^ 8 % 256
      else if x.toNat = a.toNat then v.toNat % 256
      else (s.mem x).toNat := by
  have a7 : (a + 4 + 2 + 1).toNat = a.toNat + 7 := by simp [UInt64.toNat_add]; omega
  have a6 : (a + 4 + 2).toNat = a.toNat + 6 := by simp [UInt64.toNat_add]; omega
  have a5 : (a + 4 + 1).toNat = a.toNat + 5 := by simp [UInt64.toNat_add]; omega
  have a4 : (a + 4).toNat = a.toNat + 4 := by simp [UInt64.toNat_add]; omega
  have a3 : (a + 2 + 1).toNat = a.toNat + 3 := by simp [UInt64.toNat_add]; omega
  have a2 : (a + 2).toNat = a.toNat + 2 := by simp [UInt64.toNat_add]; omega
  have a1 : (a + 1).toNat = a.toNat + 1 := by simp [UInt64.toNat_add]; omega
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp only [beq_addr x _ _ a7, beq_addr x _ _ a6, beq_addr x _ _ a5, beq_addr x _ _ a4, beq_addr x _ _ a3,
    beq_addr x _ _ a2, beq_addr x _ _ a1, beq_addr x a _ rfl]
  have hv := v.toNat_lt
  simp only [decide_eq_true_eq]
  repeat' split
  all_goals first
    | omega
    | (simp [Nat.shiftRight_eq_div_pow]; omega)
    | simp [Nat.shiftRight_eq_div_pow]

private theorem readU64_writeU64_same' (s : SvmState) (a v : UInt64) (ha : a.toNat + 8 < 2 ^ 64) :
    (s.writeU64 a v).readU64 a = v := by
  have a1 : (a + 1).toNat = a.toNat + 1 := by simp [UInt64.toNat_add]; omega
  have a2 : (a + 2).toNat = a.toNat + 2 := by simp [UInt64.toNat_add]; omega
  have a3 : (a + 3).toNat = a.toNat + 3 := by simp [UInt64.toNat_add]; omega
  have a4 : (a + 4).toNat = a.toNat + 4 := by simp [UInt64.toNat_add]; omega
  have a5 : (a + 4 + 1).toNat = a.toNat + 5 := by simp [UInt64.toNat_add]; omega
  have a6 : (a + 4 + 2).toNat = a.toNat + 6 := by simp [UInt64.toNat_add]; omega
  have a7 : (a + 4 + 3).toNat = a.toNat + 7 := by simp [UInt64.toNat_add]; omega
  have hv := v.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [readU64_toNat, readU32_toNat, readU32_toNat]
  simp only [mem_writeU64 s a v _ ha, a1, a2, a3, a4, a5, a6, a7]
  simp
  omega

/-- A 64-bit write leaves a 64-bit read of a range it does not touch unchanged. -/
private theorem readU64_writeU64_other (s : SvmState) (a b v : UInt64)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (s.writeU64 a v).readU64 b = s.readU64 b := by
  have b1 : (b + 1).toNat = b.toNat + 1 := by simp [UInt64.toNat_add]; omega
  have b2 : (b + 2).toNat = b.toNat + 2 := by simp [UInt64.toNat_add]; omega
  have b3 : (b + 3).toNat = b.toNat + 3 := by simp [UInt64.toNat_add]; omega
  have b4 : (b + 4).toNat = b.toNat + 4 := by simp [UInt64.toNat_add]; omega
  have b5 : (b + 4 + 1).toNat = b.toNat + 5 := by simp [UInt64.toNat_add]; omega
  have b6 : (b + 4 + 2).toNat = b.toNat + 6 := by simp [UInt64.toNat_add]; omega
  have b7 : (b + 4 + 3).toNat = b.toNat + 7 := by simp [UInt64.toNat_add]; omega
  have keep : ∀ x : UInt64, b.toNat ≤ x.toNat → x.toNat < b.toNat + 8 → ((s.writeU64 a v).mem x).toNat = (s.mem x).toNat := by
    intro x h1 h2
    rw [mem_writeU64 s a v x ha]
    repeat' split
    all_goals omega
  apply UInt64.toNat_inj.mp
  rw [readU64_toNat, readU32_toNat, readU32_toNat, readU64_toNat, readU32_toNat, readU32_toNat]
  rw [keep b (by omega) (by omega), keep (b + 1) (by omega) (by omega), keep (b + 2) (by omega) (by omega),
    keep (b + 3) (by omega) (by omega), keep (b + 4) (by omega) (by omega), keep (b + 4 + 1) (by omega) (by omega),
    keep (b + 4 + 2) (by omega) (by omega), keep (b + 4 + 3) (by omega) (by omega)]

/-- What a successful 32-byte key copy leaves in memory when the two ranges do not overlap: the four
    words at `dst` are the four words that were at `src`, and the words at `src` are unchanged. -/
theorem pubkeyCopy_words {dst src : Ptr} {s s' : SvmState}
    (hd : dst.toNat + 32 < 2 ^ 64) (hs : src.toNat + 32 < 2 ^ 64)
    (hsep : dst.toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ dst.toNat)
    (h : pubkeyCopy dst src s = .ok () s') :
    (s'.readU64 dst = s.readU64 src ∧ s'.readU64 (dst + 8) = s.readU64 (src + 8) ∧
      s'.readU64 (dst + 16) = s.readU64 (src + 16) ∧ s'.readU64 (dst + 24) = s.readU64 (src + 24)) ∧
    (s'.readU64 src = s.readU64 src ∧ s'.readU64 (src + 8) = s.readU64 (src + 8) ∧
      s'.readU64 (src + 16) = s.readU64 (src + 16) ∧ s'.readU64 (src + 24) = s.readU64 (src + 24)) := by
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  generalize hs1 : s.writeU64 dst (s.readU64 src) = s1 at h
  generalize hs2 : s1.writeU64 (dst + 8) (s1.readU64 (src + 8)) = s2 at h
  generalize hs3 : s2.writeU64 (dst + 16) (s2.readU64 (src + 16)) = s3 at h
  cases h
  have d8 : (dst + 8).toNat = dst.toNat + 8 := add_toNat dst 8 (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have d16 : (dst + 16).toNat = dst.toNat + 16 := add_toNat dst 16 (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have d24 : (dst + 24).toNat = dst.toNat + 24 := add_toNat dst 24 (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have c8 : (src + 8).toNat = src.toNat + 8 := add_toNat src 8 (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have c16 : (src + 16).toNat = src.toNat + 16 := add_toNat src 16 (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have c24 : (src + 24).toNat = src.toNat + 24 := add_toNat src 24 (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  -- the source words survive every write
  have k1 : ∀ b : UInt64, b = src ∨ b = src + 8 ∨ b = src + 16 ∨ b = src + 24 → s1.readU64 b = s.readU64 b := by
    intro b hb; rw [← hs1]
    rcases hb with rfl | rfl | rfl | rfl <;> exact readU64_writeU64_other s dst _ _ (by omega) (by omega) (by omega)
  have k2 : ∀ b : UInt64, b = src ∨ b = src + 8 ∨ b = src + 16 ∨ b = src + 24 → s2.readU64 b = s1.readU64 b := by
    intro b hb; rw [← hs2]
    rcases hb with rfl | rfl | rfl | rfl <;> exact readU64_writeU64_other s1 (dst + 8) _ _ (by omega) (by omega) (by omega)
  have k3 : ∀ b : UInt64, b = src ∨ b = src + 8 ∨ b = src + 16 ∨ b = src + 24 → s3.readU64 b = s2.readU64 b := by
    intro b hb; rw [← hs3]
    rcases hb with rfl | rfl | rfl | rfl <;> exact readU64_writeU64_other s2 (dst + 16) _ _ (by omega) (by omega) (by omega)
  have k4 : ∀ b : UInt64, b = src ∨ b = src + 8 ∨ b = src + 16 ∨ b = src + 24 →
      (s3.writeU64 (dst + 24) (s3.readU64 (src + 24))).readU64 b = s3.readU64 b := by
    intro b hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact readU64_writeU64_other s3 (dst + 24) _ _ (by omega) (by omega) (by omega)
  have i0 : src = src ∨ src = src + 8 ∨ src = src + 16 ∨ src = src + 24 := Or.inl rfl
  have i8 : src + 8 = src ∨ src + 8 = src + 8 ∨ src + 8 = src + 16 ∨ src + 8 = src + 24 := Or.inr (Or.inl rfl)
  have i16 : src + 16 = src ∨ src + 16 = src + 8 ∨ src + 16 = src + 16 ∨ src + 16 = src + 24 := Or.inr (Or.inr (Or.inl rfl))
  have i24 : src + 24 = src ∨ src + 24 = src + 8 ∨ src + 24 = src + 16 ∨ src + 24 = src + 24 := Or.inr (Or.inr (Or.inr rfl))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [readU64_writeU64_other s3 (dst + 24) dst _ (by omega) (by omega) (by omega), ← hs3,
      readU64_writeU64_other s2 (dst + 16) dst _ (by omega) (by omega) (by omega), ← hs2,
      readU64_writeU64_other s1 (dst + 8) dst _ (by omega) (by omega) (by omega), ← hs1]
    exact readU64_writeU64_same' s dst _ (by omega)
  · rw [readU64_writeU64_other s3 (dst + 24) (dst + 8) _ (by omega) (by omega) (by omega), ← hs3,
      readU64_writeU64_other s2 (dst + 16) (dst + 8) _ (by omega) (by omega) (by omega), ← hs2,
      readU64_writeU64_same' s1 (dst + 8) _ (by omega)]
    exact k1 _ i8
  · rw [readU64_writeU64_other s3 (dst + 24) (dst + 16) _ (by omega) (by omega) (by omega), ← hs3,
      readU64_writeU64_same' s2 (dst + 16) _ (by omega)]
    exact (k2 _ i16).trans (k1 _ i16)
  · rw [readU64_writeU64_same' s3 (dst + 24) _ (by omega)]
    exact (k3 _ i24).trans ((k2 _ i24).trans (k1 _ i24))
  · exact (k4 _ i0).trans ((k3 _ i0).trans ((k2 _ i0).trans (k1 _ i0)))
  · exact (k4 _ i8).trans ((k3 _ i8).trans ((k2 _ i8).trans (k1 _ i8)))
  · exact (k4 _ i16).trans ((k3 _ i16).trans ((k2 _ i16).trans (k1 _ i16)))
  · exact (k4 _ i24).trans ((k3 _ i24).trans ((k2 _ i24).trans (k1 _ i24)))

/-- **Create records the owner as the sender.** After the recording step of a create succeeds, the
    sender field of the state holds the four words of the key at `ownerKey`. For op 4 that key is the
    owner account's, so the vault's sender is the owner and not the delegate that signed. -/
theorem recordSender_records_owner {d ownerKey : Ptr} {s s' : SvmState}
    (hd : (d + Token.offSender).toNat + 32 < 2 ^ 64) (hs : ownerKey.toNat + 32 < 2 ^ 64)
    (hsep : (d + Token.offSender).toNat + 32 ≤ ownerKey.toNat ∨ ownerKey.toNat + 32 ≤ (d + Token.offSender).toNat)
    (h : Token.recordSender d ownerKey s = .ok () s') :
    s'.readU64 (d + Token.offSender) = s.readU64 ownerKey ∧
    s'.readU64 (d + Token.offSender + 8) = s.readU64 (ownerKey + 8) ∧
    s'.readU64 (d + Token.offSender + 16) = s.readU64 (ownerKey + 16) ∧
    s'.readU64 (d + Token.offSender + 24) = s.readU64 (ownerKey + 24) :=
  (pubkeyCopy_words hd hs hsep (by unfold Token.recordSender at h; exact h)).1

/-- The program's own key comparison, the one cancel and reclaim use to recognise the sender, accepts
    the owner key against the sender field that the create recorded. -/
theorem recorded_sender_is_owner {d ownerKey : Ptr} {s s' : SvmState}
    (hd : (d + Token.offSender).toNat + 32 < 2 ^ 64) (hs : ownerKey.toNat + 32 < 2 ^ 64)
    (hsep : (d + Token.offSender).toNat + 32 ≤ ownerKey.toNat ∨ ownerKey.toNat + 32 ≤ (d + Token.offSender).toNat)
    (h : Token.recordSender d ownerKey s = .ok () s') :
    pubkeyEq (d + Token.offSender) ownerKey s' = .ok true s' := by
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩ :=
    pubkeyCopy_words hd hs hsep (by unfold Token.recordSender at h; exact h)
  unfold pubkeyEq rawLoadU64
  simp [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, a0, a1, a2, a3, b0, b1, b2, b3]

/-! ## The pause for new creates, and the SOL ceiling

The pause is read by `create` alone. `payoutStep`, which every cancel, release and reclaim goes through,
takes the instruction, the sender check, two times and two amounts: no pause flag is among its inputs,
so the theorems above hold word for word whether creates are paused or not. -/

/-- A pause account that was not made yet lets every create go on. -/
theorem create_allowed_when_never_made (p : UInt8) : Pause.createAllowed false p = true := by
  simp [Pause.createAllowed]

/-- With the pause account made, a create goes on exactly when the flag is 0. -/
theorem create_allowed_iff_flag_zero (p : UInt8) : Pause.createAllowed true p = true ↔ p = 0 := by
  simp [Pause.createAllowed]

/-- **A resume needs the upgrade authority**: nobody else can clear the flag. -/
theorem resume_needs_upgrade_authority {a g : Bool} (h : Pause.setPauseAllowed 0 a g = true) : a = true := by
  simpa [Pause.setPauseAllowed] using h

/-- **The guardian can pause and nothing else**: the only flag it may write is 1. -/
theorem guardian_only_pauses {f : UInt8} (h : Pause.setPauseAllowed f false true = true) : f = 1 := by
  unfold Pause.setPauseAllowed at h
  by_cases h1 : f = 1
  · exact h1
  · simp [h1] at h

/-- A signer that is neither the upgrade authority nor the guardian can write no flag at all. -/
theorem stranger_cannot_set_pause (f : UInt8) : Pause.setPauseAllowed f false false = false := by
  unfold Pause.setPauseAllowed
  by_cases h1 : f = 1 <;> by_cases h0 : f = 0 <;> simp [h1, h0]

/-- Only 0 and 1 are ever written as the flag. -/
theorem set_pause_flag_is_bit {f : UInt8} {a g : Bool} (h : Pause.setPauseAllowed f a g = true) : f = 0 ∨ f = 1 := by
  unfold Pause.setPauseAllowed at h
  by_cases h1 : f = 1
  · exact Or.inr h1
  · by_cases h0 : f = 0
    · exact Or.inl h0
    · simp [h1, h0] at h

/-- The SOL ceiling is 5 SOL and sits above the minimum, so some amount is always accepted. -/
theorem maxAmount_eq : maxAmount = 5000000000 ∧ minAmount ≤ maxAmount := by decide

/-! ## The mint list of the token program

The list is read by the two creates alone. Like the pause flag, it is no input of `payoutStep`, so the
theorems on cancel, release and reclaim hold word for word for a vault whose mint left the list. -/

/-- **A mint that is not on the list is refused**: a scan that found no entry lists nothing. -/
theorem unlisted_mint_rejected (made : Bool) : Mints.mintListed made Mints.mSlots = false := by
  simp [Mints.mintListed]

/-- A list account that was not made yet lists no mint at all. -/
theorem list_never_made_lists_nothing (slot : UInt64) : Mints.mintListed false slot = false := by
  simp [Mints.mintListed]

/-- With the list made, a mint is listed exactly when the scan found its entry inside the list. -/
theorem mint_listed_iff_entry_found (slot : UInt64) :
    Mints.mintListed true slot = true ↔ slot < Mints.mSlots := by
  simp [Mints.mintListed]

/-- **A create takes at most the mint's ceiling.** -/
theorem within_cap_iff (cap amount : UInt64) : Mints.withinCap cap amount = true ↔ amount ≤ cap := by
  simp [Mints.withinCap]

/-- A ceiling of 0 accepts no amount a create can carry (a create requires `amount > 0`). -/
theorem zero_cap_accepts_nothing {amount : UInt64} (h : Mints.withinCap 0 amount = true) : amount = 0 := by
  have := (within_cap_iff 0 amount).mp h
  exact UInt64.le_antisymm this (UInt64.zero_le)

/-- A write for a mint that has an entry goes to that entry: one mint has at most one entry. -/
theorem update_goes_to_own_entry {hit : UInt64} (free : UInt64) (h : hit < Mints.mSlots) :
    Mints.targetSlot hit free = hit := by
  simp [Mints.targetSlot, h]

/-- **Every write lands inside the list**: the entry written is one of the 8. -/
theorem set_cap_writes_inside_list {cap hit free : UInt64} (h : Mints.setCapAllowed cap hit free = true) :
    Mints.targetSlot hit free < Mints.mSlots := by
  unfold Mints.setCapAllowed at h
  by_cases hc : cap = 0
  · simp [hc] at h
    simp [Mints.targetSlot, h]
  · simpa [hc] using h

/-- A removal needs the mint's own entry: it can clear no other mint's. -/
theorem removal_needs_own_entry {hit free : UInt64} (h : Mints.setCapAllowed 0 hit free = true) :
    hit < Mints.mSlots := by
  simpa [Mints.setCapAllowed] using h

/-- The list account is its header and 8 entries, no more. -/
theorem mSize_eq : Mints.mSize = Mints.offEntries + Mints.mSlots * Mints.entrySize := by decide

end ProtectedTransfer.Verify
