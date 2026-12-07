# Totality-bridge

<!-- HEAD (tools/status.py) -->
Both, not one. The chain fixes no logical principle at its base. Excluded middle, choice and the rest enter as hypotheses ("C → X"), each with its derivation listed in AXIOM_SOURCES. Constructive work uses the chain as it is; classical work supplies the principles it needs. Contributions of both kinds are accepted and recorded as such.

Why some bridged theorems stay bridged. The chain's rationals (LibRat.Q), reals (realQ, rational Cauchy sequences) and complex numbers (complexQ) are built and used with no axioms. Mathlib (and, for some rational-number operations, Lean's core library) builds ℚ, ℝ and ℂ on Lean's standard axioms (propext, Classical.choice, Quot.sound). A correspondence theorem mentions both sides, so it inherits those axioms from these definitions, however it is proved. Such theorems are marked "axioms from Mathlib's definitions" or "axioms from Lean core definitions"; every theorem whose statement stays on the chain's side can be made native.
<!-- /HEAD -->


The dependency chain of The Totality Theorem is written in Lean 4 core only: its library
(`lib_shared`, here in `chain/`) never imports Mathlib, and its theorems use no axioms.
This repository imports **both** the chain and [Mathlib](https://github.com/leanprover-community/mathlib4)
(`v4.36.0`, the chain's toolchain `leanprover/lean4:v4.36.0`) and does two things:

1. **Correspondence of definitions.** The chain's number systems are Mathlib's, with the same
   operations and order:

   | chain | Mathlib | file | main statement |
   |---|---|---|---|
   | `Nat`, `LibSemi.natS` | ℕ | `Bridge/NatInt.lean` | `natS_eq`, `nat_le_eq` (by `rfl`) |
   | `Int`, `LibInt.intR` | ℤ | `Bridge/NatInt.lean` | `intR_eq`, `int_le_eq` (by `rfl`) |
   | `LibRat.Q`, `ratR`, `ratPos` (reduced fractions) | ℚ | `Bridge/Rat.lean` | `ratIso : Q ≃+*o ℚ`, `rat_corr` |
   | `LibCReal.realQ` (Cauchy reals, equality ≈) | ℝ | `Bridge/Real.lean` | `realIso : RQ ≃+*o ℝ` (RQ = chain reals mod ≈), `real_corr` |
   | `LibCxReal.complexQ` (pairs of chain reals) | ℂ | `Bridge/Complex.lean` | `cxIso : CQ ≃+* ℂ`, `cx_corr` |

   For ℝ the map is `toReal x = Real.mk (toRat ∘ x)`: x ≈ y iff `toReal x = toReal y`, it is onto,
   it carries the chain's `add`/`mul`/`neg`/`0`/`1`, `RPos` to `0 < ·` and `NonNeg` to `0 ≤ ·`.

2. **Mathlib theorems moved to the chain in the form "C → X".** X speaks only of the chain's own
   objects; C is `Bridge.Classical3`, the principles that Mathlib's proofs rest on (excluded middle,
   choice, propositional extensionality, quotients). Where the chain derives each principle is
   recorded in [AXIOM_SOURCES.md](AXIOM_SOURCES.md) (entries AS-LEM, AS-AC, AS-PE, AS-QUOT), and each
   such theorem's docstring names those entries. Examples (`Bridge/Transfer.lean`):
   `sqrt_exists_mathlib` (square roots of nonnegative chain reals, from `Real.sqrt`) and
   `cx_sqrt_exists_mathlib` (square roots of chain complex numbers, from ℂ algebraically closed);
   both statements are now also proved natively in the chain (`sqrt_exists`, `cx_sqrt_exists`).

Every theorem is tagged **native** (no axioms) or **bridged** (through Mathlib); the counts and the
order in which bridged theorems are to be replaced by native ones are in
[BRIDGE_STATUS.md](BRIDGE_STATUS.md). `python3 tools/status.py` checks each tag against `#print axioms`.

Related: the open entries of the chain and their contribution rules are in the annex
[totality-open](https://github.com/Edward388/totality-open) (its
[AXIOM_SOURCES.md](https://github.com/Edward388/totality-open/blob/main/AXIOM_SOURCES.md) is the
public copy of the principles list).

## Build

```
lake exe cache get   # Mathlib oleans
lake build
python3 tools/status.py
```

`chain/` is refreshed from the chain with `python3 tools/sync_chain.py` (copies the import closure of
`Bridge/`, byte for byte). The chain itself does not depend on this repository.

## License

Apache License 2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)), as for the annex.
