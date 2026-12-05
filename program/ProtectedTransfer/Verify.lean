/-
  Kernel-checked properties of `ProtectedTransfer.payoutStep`, the function every payout of the
  program goes through, as lean-svm runs it (`SolanaM` over `SvmState`). Feasibility sketch only.
-/
import ProtectedTransfer.Program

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
    and only before the timer ends. -/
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

end ProtectedTransfer.Verify
