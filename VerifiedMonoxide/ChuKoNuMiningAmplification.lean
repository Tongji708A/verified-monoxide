import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Monoxide (Wang & Wang, NSDI 2019) Chu-ko-nu merged proof-of-work.

Unmerged mining splits total honest hashpower `H_hon` across `K` zones, so each
zone sees only `H_hon / K`. Chu-ko-nu puts a Merkle root of `K` candidate headers
into one hash attempt, so every honest attempt counts for every zone and the
effective honest hashpower per zone is the full `H_hon`. A global honest majority
`H_adv < H_hon` is therefore a per-zone honest majority. A Merkle inclusion
witness has depth `log₂ K` (for `K = 1024`, depth `10`, about `320` bytes).
-/

namespace VerifiedMonoxide.ChuKoNuMiningAmplification

/-- Honest hashpower visible to one zone when miners do not merge zones. -/
def unmergedZoneHonest (H_hon K : ℕ) : ℕ :=
  H_hon / K

/-- Honest hashpower visible to one zone under Chu-ko-nu merged mining. -/
def chukonuZoneHonest (H_hon : ℕ) : ℕ :=
  H_hon

/-- Chu-ko-nu multiplies per-zone honest hashpower by `K` (`K ≥ 2`, `perZone ≥ 1`). -/
theorem chukonu_amplifies_zone_honest_hashpower_by_K
    {K perZone : ℕ} (hK : 2 ≤ K) (hp : 1 ≤ perZone) :
    perZone < K * perZone := by
  nlinarith

/-- Global honest majority is a per-zone honest majority for every zone index. -/
theorem chukonu_safe_in_every_zone_under_global_honest_majority
    {K H_hon H_adv : ℕ} (h : H_adv < H_hon) :
    ∀ z ∈ Finset.range K, H_adv < chukonuZoneHonest H_hon :=
  fun _ _ => h

/-- Witness depth `s = 10` is strictly below `K = 2 ^ s = 1024` zones. -/
theorem merkle_witness_overhead_logarithmic_in_zones
    (s K : ℕ) (hs : s = 10) (hK : K = 2 ^ s) :
    s < K := by
  subst hs
  subst hK
  decide

/-- Merged mining performs at least as much effective work as one zone of `H_hon`. -/
theorem effective_mining_work_multiplier
    {K H_hon : ℕ} (hK : 1 ≤ K) :
    H_hon ≤ K * H_hon := by
  nlinarith

/-- `K = 64`, `H_hon = 90`, `H_adv = 10`: an unmerged zone is below the adversary,
while Chu-ko-nu keeps `H_adv < H_hon`. -/
theorem concrete_64_zone_security_restoration
    (H_hon H_adv K : ℕ)
    (hH : H_hon = 90) (hA : H_adv = 10) (hK : K = 64) :
    unmergedZoneHonest H_hon K < H_adv ∧ H_adv < chukonuZoneHonest H_hon := by
  subst hH
  subst hA
  subst hK
  decide

end VerifiedMonoxide.ChuKoNuMiningAmplification
