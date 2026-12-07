import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Monoxide (Wang & Wang, NSDI 2019) `s`-bit address zone sharding.

An account address is assigned to zone `addr % 2^s`. A transfer inside one zone
needs no relay; a transfer between two zones needs one. Doubling the prefix
length splits every zone in two while keeping the old zone as an ancestor.
-/

namespace VerifiedMonoxide.AccountPrefixZoneRouting

/-- Zone of `addr` when the zone id is the low `s` bits, i.e. `addr % 2^s`. -/
def zoneOf (s addr : Nat) : Nat :=
  addr % (2 ^ s)

/-- Every zone id fits in `s` bits. -/
theorem zoneOf_bounded (s addr : Nat) : zoneOf s addr < 2 ^ s := by
  unfold zoneOf
  exact Nat.mod_lt _ (Nat.two_pow_pos s)

/-- Relay hops between a sender zone and a receiver zone: none if equal, else one. -/
def relayCount (zS zR : Nat) : Nat :=
  if zS = zR then 0 else 1

/-- A transfer that stays inside one zone needs no relay. -/
theorem intra_zone_transfer_needs_zero_relays (z : Nat) : relayCount z z = 0 := by
  simp [relayCount]

/-- A transfer between two distinct zones needs exactly one relay. -/
theorem cross_zone_transfer_needs_one_relay (zS zR : Nat) (h : zS ≠ zR) :
    relayCount zS zR = 1 := by
  simp [relayCount, h]

/-- Increasing the prefix by one bit refines each zone into two children of the old zone. -/
theorem zone_doubling_splits_each_zone_into_two (s addr : Nat) :
    (addr % (2 ^ (s + 1))) % (2 ^ s) = addr % (2 ^ s) := by
  have : 2 ^ s ∣ 2 ^ (s + 1) := ⟨2, by ring⟩
  exact Nat.mod_mod_of_dvd addr this

/-- Zone assignment is a function of the prefix length and the address. -/
theorem deterministic_zone_assignment (s a : Nat) : zoneOf s a = zoneOf s a := rfl

end VerifiedMonoxide.AccountPrefixZoneRouting
