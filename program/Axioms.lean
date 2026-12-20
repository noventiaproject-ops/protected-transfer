import ProtectedTransfer
open ProtectedTransfer.Verify
#print axioms cancel_requires_sender
#print axioms cancel_pays_only_sender
#print axioms release_after_timer
#print axioms payout_conserves
#print axioms only_cancel_release_or_reclaim
#print axioms payout_drains_vault
#print axioms reclaimDelay_eq
#print axioms reclaim_requires_sender_and_delay
#print axioms reclaim_pays_only_sender
#print axioms reclaim_before_delay_rejected
#print axioms reclaim_non_sender_rejected
#print axioms cancel_non_sender_rejected
#print axioms minAmount_ge_legacy_rent_exempt_zero
#print axioms pubkeyCopy_words
#print axioms recordSender_records_owner
#print axioms recorded_sender_is_owner
#print axioms create_allowed_when_never_made
#print axioms create_allowed_iff_flag_zero
#print axioms resume_needs_upgrade_authority
#print axioms guardian_only_pauses
#print axioms stranger_cannot_set_pause
#print axioms set_pause_flag_is_bit
#print axioms maxAmount_eq
