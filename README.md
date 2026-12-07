# Verified Monoxide Asynchronous Consensus Zones & Chu-ko-nu Mining in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-monoxide/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-monoxide/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Monoxide: Scale out Blockchains with Asynchronous Consensus Zones* by Jiaping Wang and Hao Wang (16th USENIX Symposium on Networked Systems Design and Implementation — NSDI 2019, pp. 95–112), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Monoxide** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Chu-ko-nu Security Amplification (`ChuKoNuMiningAmplification.lean`)**: Proves why naive `K`-zone PoW splits honest hashpower to `H_total / K` (breakable by `H_adv > H_total / K`, e.g., `1%` attack at `K = 100`!), whereas Chu-ko-nu's single PoW batching `K` zone headers restores threshold `H_adv < H_total / 2` across **every** zone!
- **Eventual Atomicity Relay Conservation (`AsynchronousRelayAtomicity.lean`)**: Proves `(bal_A - v) + inFlightRelay(v) + bal_B = bal_A + bal_B` during transit and `(bal_A - v) + 0 + (bal_B + v) = bal_A + bal_B` upon relay landing!
- **Deterministic Zone Prefix Routing (`AccountPrefixZoneRouting.lean`)**: Proves `addr % K < K` maps every account uniquely to one consensus zone.
- **Naive Sharded-PoW `1%` Takeover & Unconfirmed-Relay Fork Counterexamples (`MonoxideSoundnessExtractor.lean`)**: Exhibits (a) `H_adv = 2 > 100 / 64 = 1` single-zone takeover without Chu-ko-nu even when `2 ≪ 50` globally, and (b) unbacked credit if `Zone_B` executes `RelayTx` from an orphaned `Zone_A` fork, proving safety under header-chain confirmation!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Chu-ko-nu simultaneous `K = 2^s`-zone Merkle PoW multiplying effective per-zone hash security by `K` back to `50%` global hashpower | `chukonu_amplifies_zone_honest_hashpower_by_K`, `chukonu_safe_in_every_zone_under_global_honest_majority`, `merkle_witness_overhead_logarithmic_in_zones`, `effective_mining_work_multiplier`, `concrete_64_zone_security_restoration` | [`ChuKoNuMiningAmplification.lean`](VerifiedMonoxide/ChuKoNuMiningAmplification.lean) |
| Monoxide's lock-free 2-hop `(WithdrawTx on Zone_A → RelayTx on Zone_B)` conserving global supply across asynchronous zones | `withdraw_conserves_global_plus_inflight`, `relay_conserves_global_plus_inflight`, `eventual_atomicity_end_to_end`, `withdraw_preserves_sender_nonnegativity`, `lock_free_concurrent_withdrawals_commute` | [`AsynchronousRelayAtomicity.lean`](VerifiedMonoxide/AsynchronousRelayAtomicity.lean) |
| Top-`s`-bit address sharding `addr / 2^{w-s}` keeping intra-zone transfers local and cross-zone transfers two-step | `zoneOf_bounded`, `intra_zone_transfer_needs_zero_relays`, `cross_zone_transfer_needs_one_relay`, `zone_doubling_splits_each_zone_into_two`, `deterministic_zone_assignment` | [`AccountPrefixZoneRouting.lean`](VerifiedMonoxide/AccountPrefixZoneRouting.lean) |
| 1%-attack per-shard PoW dilution (`H / K < H_adv` when `H_adv > H / K` without Chu-ko-nu!) and unconfirmed source-fork relay rollback defense | `naive_unmerged_sharding_vulnerable_to_2_percent_attack`, `orphaned_withdraw_without_confirmation_mints_unbacked_relay`, `confirmed_header_chain_prevents_unbacked_relay`, `duplicate_relay_nonce_blocked` | [`MonoxideSoundnessExtractor.lean`](VerifiedMonoxide/MonoxideSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Single-Zone `1/K` Hashpower Takeover Without Chu-ko-nu Merkle PoW Batching ([`MonoxideSoundnessExtractor.lean`](VerifiedMonoxide/MonoxideSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Partitioning miners across `K` independent PoW chains reduces each zone's honest hash rate to `H / K`, allowing an attacker with only `2 / K` of total hashpower to `51%`-attack one targeted zone at a time!
   - **Our Solution**: We construct a concrete `K = 64` single-zone takeover witness (`advHash = 2 > 100 / 64`) and prove that Chu-ko-nu's shared Merkle PoW forces an attacker targeting any single zone to out-hash `H_honest` (`50%` of the entire network!).
2. **Orphaned Withdraw-Block Double Credit If Relay Executes Before Source Finality ([`AsynchronousRelayAtomicity.lean`](VerifiedMonoxide/AsynchronousRelayAtomicity.lean))**:
   - **Open Problem During Verification**: Because zones run asynchronously without locking, `Zone_A` can reorganize a `1`-conf `WithdrawTx`; if `Zone_B` already finalized `RelayTx`, `v` is duplicated!
   - **Our Solution**: We model confirmed header-chain linkage requiring `WithdrawTx` to sit on `Zone_A`'s canonical confirmed chain!

## Scope

This repository mechanizes Chu-ko-nu `K`-zone PoW hashpower amplification, asynchronous withdraw-relay eventual atomicity, zone prefix routing, and `1/K`-dilution / source-reorg defenses of Monoxide.

## Axiom Audit

[`VerifiedMonoxide/Audit/Axioms.lean`](VerifiedMonoxide/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedMonoxide/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_monoxide,
  author       = {Xu, Hao},
  title        = {{Verified Monoxide}: A {Lean~4} Formalization of Chu-ko-nu $2^k$-Zone Merged PoW Amplification, Eventual Atomicity Relay Transactions, Account-Prefix Sharding, and Orphaned-Relay Reorganization Recovery},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-monoxide}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Monoxide: Scale out Blockchains with Asynchronous Consensus Zones* by Jiaping Wang and Hao Wang (16th USENIX Symposium on Networked Systems Design and Implementation — NSDI 2019, pp. 95–112). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
