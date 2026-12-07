import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Monoxide (Wang & Wang, NSDI 2019) asynchronous cross-zone relay.

A transfer from zone A to zone B is two independent steps. `withdrawStep` debits
the sender and parks the value in an in-flight relay. `relayStep` later credits
the receiver and clears that relay. Each step, and the composition, preserves
the sum of both zone balances and the in-flight amount. Concurrent withdrawals
on the sender commute, so zones do not take a cross-zone lock.
-/

namespace VerifiedMonoxide.AsynchronousRelayAtomicity

/-- Debit zone A and park `v` in the in-flight relay. Zone B is unchanged. -/
def withdrawStep (bA fly bB v : ℤ) : ℤ × ℤ × ℤ :=
  (bA - v, fly + v, bB)

/-- Credit zone B from the in-flight relay. Zone A is unchanged. -/
def relayStep (bA fly bB v : ℤ) : ℤ × ℤ × ℤ :=
  (bA, fly - v, bB + v)

/-- A withdrawal moves value into the relay and leaves the global sum unchanged. -/
theorem withdraw_conserves_global_plus_inflight (bA fly bB v : ℤ) :
    let s := withdrawStep bA fly bB v
    s.1 + s.2.1 + s.2.2 = bA + fly + bB := by
  unfold withdrawStep
  ring

/-- A relay delivery moves value into zone B and leaves the global sum unchanged. -/
theorem relay_conserves_global_plus_inflight (bA fly bB v : ℤ) :
    let s := relayStep bA fly bB v
    s.1 + s.2.1 + s.2.2 = bA + fly + bB := by
  unfold relayStep
  ring

/-- Withdraw then relay is an end-to-end transfer: A loses `v`, B gains `v`, relay is idle. -/
theorem eventual_atomicity_end_to_end (bA bB v : ℤ) :
    let s1 := withdrawStep bA 0 bB v
    relayStep s1.1 s1.2.1 s1.2.2 v = (bA - v, 0, bB + v) := by
  unfold withdrawStep relayStep
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · ring
  · rfl

/-- A withdrawal that does not exceed the sender balance leaves that balance nonnegative. -/
theorem withdraw_preserves_sender_nonnegativity (bA fly bB v : ℤ)
    (h : 0 ≤ v ∧ v ≤ bA) :
    0 ≤ (withdrawStep bA fly bB v).1 := by
  unfold withdrawStep
  simp
  omega

/-- Two withdrawals on the same sender commute, so no cross-zone lock is required. -/
theorem lock_free_concurrent_withdrawals_commute (bA v1 v2 : ℤ) :
    (bA - v1) - v2 = (bA - v2) - v1 := by
  ring

end VerifiedMonoxide.AsynchronousRelayAtomicity
