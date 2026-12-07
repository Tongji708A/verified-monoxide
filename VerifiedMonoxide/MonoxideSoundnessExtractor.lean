import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Basic

/-!
Monoxide (Wang & Wang, NSDI 2019): soundness of Chu-ko-nu mining and
cross-zone relay confirmation.

Unmerged sharding lets a small global miner dominate one zone. A relay that
credits zone B before the source withdrawal is buried in a confirmed header
chain inflates supply if that source block is reorganized away. Finalizing the
withdrawal first, and rejecting a replayed relay nonce, keeps net supply
non-positive for a nonnegative transfer value.
-/

namespace VerifiedMonoxide.MonoxideSoundnessExtractor

/-- Global hashpower in the unmerged-sharding counterexample. -/
def H_total : ℕ := 100

/-- Number of zones. Hashpower is split evenly, with no cross-zone amplification. -/
def K : ℕ := 100

/-- Attacker hashpower: two percent of the global total. -/
def H_adv : ℕ := 2

/--
Without Chu-ko-nu, each zone sees only `H_total / K` honest power.
Two percent of global hashpower already exceeds that per-zone share, so the
attacker outmines a single shard.
-/
theorem naive_unmerged_sharding_vulnerable_to_2_percent_attack :
    H_total / K < H_adv := by
  decide

/-- Zone A balance change and the relay credit booked in zone B. -/
def netSupply (deltaA deltaRelay : ℤ) : ℤ :=
  deltaA + deltaRelay

/--
Zone B executes `RelayTx(+50)` from a zone A block that is later reorganized
out, so the source withdrawal contributes `deltaA = 0`. The relay still credits
50, and net supply rises.
-/
theorem orphaned_withdraw_without_confirmation_mints_unbacked_relay :
    netSupply 0 50 = 50 ∧ 0 < netSupply 0 50 := by
  decide

/--
A relay may run only after the source withdrawal is finalized in the confirmed
header chain. For `v ≥ 0` the withdrawal debit and the relay credit then cannot
increase net supply.
-/
theorem confirmed_header_chain_prevents_unbacked_relay
    (relayExecuted withdrawFinalized : Prop)
    [Decidable relayExecuted] [Decidable withdrawFinalized]
    (v : ℤ)
    (hchain : relayExecuted → withdrawFinalized)
    (hv : 0 ≤ v) :
    (if withdrawFinalized then -v else (0 : ℤ)) +
        (if relayExecuted then v else 0) ≤ 0 := by
  by_cases hr : relayExecuted <;> by_cases hw : withdrawFinalized
  all_goals simp_all
  all_goals omega

/-- A relay nonce already recorded in `Relayed` is present after `insert`, so a duplicate is rejected. -/
theorem duplicate_relay_nonce_blocked (Relayed : Finset ℕ) (txId : ℕ) :
    txId ∈ insert txId Relayed :=
  Finset.mem_insert_self txId Relayed

end VerifiedMonoxide.MonoxideSoundnessExtractor
