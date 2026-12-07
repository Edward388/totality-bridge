# BRIDGE_STATUS

<!-- HEAD (tools/status.py) -->
Both, not one. The chain fixes no logical principle at its base. Excluded middle, choice and the rest enter as hypotheses ("C → X"), each with its derivation listed in AXIOM_SOURCES. Constructive work uses the chain as it is; classical work supplies the principles it needs. Contributions of both kinds are accepted and recorded as such.

Why some bridged theorems stay bridged. The chain's rationals (LibRat.Q), reals (realQ, rational Cauchy sequences) and complex numbers (complexQ) are built and used with no axioms. Mathlib (and, for some rational-number operations, Lean's core library) builds ℚ, ℝ and ℂ on Lean's standard axioms (propext, Classical.choice, Quot.sound). A correspondence theorem mentions both sides, so it inherits those axioms from these definitions, however it is proved. Such theorems are marked "axioms from Mathlib's definitions" or "axioms from Lean core definitions"; every theorem whose statement stays on the chain's side can be made native.
<!-- /HEAD -->


Every theorem of `Bridge/` carries a tag, the first word of its docstring:

- **native**: proved without Mathlib's proofs; `#print axioms` prints "does not depend on any axioms".
- **bridged**: proved through Mathlib; `#print axioms` prints `propext`, `Classical.choice`, `Quot.sound`.
  A bridged theorem whose statement speaks only of chain objects is stated as `Classical3 → X`
  (`Bridge/Principles.lean`; the principles' sources are the entries AS-LEM, AS-AC, AS-PE, AS-QUOT of
  [AXIOM_SOURCES.md](AXIOM_SOURCES.md)).

The counts below are written by `python3 tools/status.py`, which reads the `#print axioms` output and
fails if a tag disagrees with it.

## Counts

Tags: **[bridged]** = proof goes through Mathlib and the chain has no native proof yet; **[bridged-reference]** = a Mathlib proof kept only to cross-check a native theorem of the same statement (not counted as bridged); **[native]** = no axioms ("formerly bridged" marks the theorems switched from bridged to native).

<!-- COUNTS (tools/status.py) -->
| kind | where | theorems |
|---|---|---|
| bridged | Bridge/ (proof goes through Mathlib) | 38 |
| of which: axioms from Mathlib's definitions | Bridge/ (the statement mentions Mathlib definitions built with axioms) | 26 |
| of which: axioms from Lean core definitions | Bridge/ (the statement mentions Lean core (Init.*) definitions of ℚ built with axioms) | 11 |
| of which: can be made native | Bridge/ (statement axiom-free; the axioms come from the proof) | 0 |
| of which: the principles C themselves | Bridge/ (`classical3`: Lean's axioms give C by construction) | 1 |
| bridged-reference | Bridge/ (Mathlib proof kept only as a cross-check of a native theorem) | 5 |
| native | Bridge/ (no axioms) | 29 |
| of which converted bridged -> native | Bridge/ | 10 |
| native | chain/ (copies of the chain modules used here) | 608 |

### Native targets (can be made native)

- none: every bridged theorem whose statement stays on the chain's side has been made native.

### Where the axioms of the bridged theorems come from

Constants of the statement that carry axioms (module in brackets; `Init.*` is Lean core, `Mathlib.*` Mathlib):

| theorem | split | statement axioms | from (constant [module]) |
|---|---|---|---|
| `Bridge.cx_eqv_iff` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex] |
| `Bridge.toCx_add` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex], `Complex.instAdd` [Mathlib.Basic.Complex.Basic] |
| `Bridge.toCx_mul` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex], `Complex.instMul` [Mathlib.Basic.Complex.Basic] |
| `Bridge.toCx_neg` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex], `Complex.instNeg` [Mathlib.Basic.Complex.Basic] |
| `Bridge.toCx_zero` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex], `Complex.instZero` [Mathlib.Basic.Complex.Basic] |
| `Bridge.toCx_one` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex], `Complex.instOne` [Mathlib.Basic.Complex.Basic] |
| `Bridge.toCx_I` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex], `Complex.I` [Mathlib.Basic.Complex.Basic] |
| `Bridge.toCx_conj` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex], `Complex.instCommSemiring` [Mathlib.Basic.Complex.Basic], `starRingEnd` [Mathlib.Algebra.Star.Basic], `Complex.instStarRing` [Mathlib.Basic.Complex.Basic] |
| `Bridge.toCx_surj` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex] |
| `Bridge.toCxQ_bij` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCxQ` [Bridge.Complex] |
| `Bridge.cx_corr` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Complex` [Mathlib.Basic.Complex.Basic], `Bridge.toCx` [Bridge.Complex], `Complex.instAdd` [Mathlib.Basic.Complex.Basic], `Complex.instMul` [Mathlib.Basic.Complex.Basic], `Complex.instNeg` [Mathlib.Basic.Complex.Basic], `Complex.instZero` [Mathlib.Basic.Complex.Basic], `Complex.instOne` [Mathlib.Basic.Complex.Basic], `Complex.I` [Mathlib.Basic.Complex.Basic] |
| `Bridge.classical3` | principle C itself | none | — |
| `Bridge.toRat_eq_div` | axioms from Lean core definitions | Classical.choice, Quot.sound, propext | `Rat.instDiv` [Init.Data.Rat.Basic], `Rat.instIntCast` [Init.Data.Rat.Basic], `Rat.instNatCast` [Init.Data.Rat.Basic] |
| `Bridge.toRat_normQ` | axioms from Lean core definitions | Classical.choice, Quot.sound, propext | `Rat.instDiv` [Init.Data.Rat.Basic], `Rat.instIntCast` [Init.Data.Rat.Basic], `Rat.instNatCast` [Init.Data.Rat.Basic] |
| `Bridge.toRat_add` | axioms from Lean core definitions | Classical.choice, Quot.sound, propext | `Rat.instAdd` [Init.Data.Rat.Basic] |
| `Bridge.toRat_mul` | axioms from Lean core definitions | Classical.choice, Quot.sound, propext | `Rat.instMul` [Init.Data.Rat.Basic] |
| `Bridge.toRat_zero` | axioms from Lean core definitions | Quot.sound, propext | `Rat.instOfNat` [Init.Data.Rat.Basic] |
| `Bridge.toRat_one` | axioms from Lean core definitions | Quot.sound, propext | `Rat.instOfNat` [Init.Data.Rat.Basic] |
| `Bridge.nn_iff` | axioms from Lean core definitions | Quot.sound, propext | `Rat.instOfNat` [Init.Data.Rat.Basic] |
| `Bridge.rat_corr` | axioms from Lean core definitions | Classical.choice, Quot.sound, propext | `Rat.instAdd` [Init.Data.Rat.Basic], `Rat.instMul` [Init.Data.Rat.Basic], `Rat.instOfNat` [Init.Data.Rat.Basic] |
| `Bridge.toRat_sub` | axioms from Lean core definitions | Classical.choice, Quot.sound, propext | `Rat.instSub` [Init.Data.Rat.Basic] |
| `Bridge.posE_iff` | axioms from Lean core definitions | Quot.sound, propext | `Rat.instOfNat` [Init.Data.Rat.Basic] |
| `Bridge.close_iff` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `abs` [Mathlib.Algebra.Order.Group.Unbundled.Abs], `Rat.instLattice` [Mathlib.Algebra.Order.Ring.Unbundled.Rat], `Rat.addGroup` [Mathlib.Data.Rat.Defs], `Rat.instSub` [Init.Data.Rat.Basic] |
| `Bridge.posE_ofRat` | axioms from Lean core definitions | Quot.sound, propext | `Rat.instOfNat` [Init.Data.Rat.Basic] |
| `Bridge.isCau_of` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `IsCauSeq` [Mathlib.Algebra.Order.CauSeq.Basic], `Rat.instField` [Mathlib.Algebra.Field.Rat], `Rat.linearOrder` [Mathlib.Algebra.Order.Ring.Unbundled.Rat], `Rat.instIsStrictOrderedRing` [Mathlib.Algebra.Order.Ring.Rat], `DivisionRing.toRing` [Mathlib.Algebra.Field.Defs], `Rat.instDivisionRing` [Mathlib.Algebra.Field.Rat], `abs` [Mathlib.Algebra.Order.Group.Unbundled.Abs], `Rat.instLattice` [Mathlib.Algebra.Order.Ring.Unbundled.Rat], `Rat.addGroup` [Mathlib.Data.Rat.Defs] |
| `Bridge.cauchy_of` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `IsCauSeq` [Mathlib.Algebra.Order.CauSeq.Basic], `Rat.instField` [Mathlib.Algebra.Field.Rat], `Rat.linearOrder` [Mathlib.Algebra.Order.Ring.Unbundled.Rat], `Rat.instIsStrictOrderedRing` [Mathlib.Algebra.Order.Ring.Rat], `DivisionRing.toRing` [Mathlib.Algebra.Field.Defs], `Rat.instDivisionRing` [Mathlib.Algebra.Field.Rat], `abs` [Mathlib.Algebra.Order.Group.Unbundled.Abs], `Rat.instLattice` [Mathlib.Algebra.Order.Ring.Unbundled.Rat], `Rat.addGroup` [Mathlib.Data.Rat.Defs] |
| `Bridge.seqOf_ofCau` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `CauSeq` [Mathlib.Algebra.Order.CauSeq.Basic], `Rat.instField` [Mathlib.Algebra.Field.Rat], `Rat.linearOrder` [Mathlib.Algebra.Order.Ring.Unbundled.Rat], `Rat.instIsStrictOrderedRing` [Mathlib.Algebra.Order.Ring.Rat], `DivisionRing.toRing` [Mathlib.Algebra.Field.Defs], `Rat.instDivisionRing` [Mathlib.Algebra.Field.Rat], `abs` [Mathlib.Algebra.Order.Group.Unbundled.Abs], `Rat.instLattice` [Mathlib.Algebra.Order.Ring.Unbundled.Rat], `Rat.addGroup` [Mathlib.Data.Rat.Defs], `Bridge.seqOf` [Bridge.Real], `Bridge.ofCau` [Bridge.Real] |
| `Bridge.eqv_iff` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real] |
| `Bridge.toReal_add` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real], `Real.instAdd` [Mathlib.Basic.Real.Basic] |
| `Bridge.toReal_mul` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real], `Real.instMul` [Mathlib.Basic.Real.Basic] |
| `Bridge.toReal_neg` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real], `Real.instNeg` [Mathlib.Basic.Real.Basic] |
| `Bridge.toReal_zero` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real], `Real.instZero` [Mathlib.Basic.Real.Basic] |
| `Bridge.toReal_one` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real], `Real.instOne` [Mathlib.Basic.Real.Basic] |
| `Bridge.toReal_surj` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real] |
| `Bridge.rpos_iff` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Real.instLT` [Mathlib.Basic.Real.Basic], `Real.instZero` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real] |
| `Bridge.nonneg_iff` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Real.instLE` [Mathlib.Basic.Real.Basic], `Real.instZero` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real] |
| `Bridge.toRealQ_bij` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toRealQ` [Bridge.Real] |
| `Bridge.real_corr` | axioms from Mathlib's definitions | Classical.choice, Quot.sound, propext | `Real` [Mathlib.Basic.Real.Basic], `Bridge.toReal` [Bridge.Real], `Real.instAdd` [Mathlib.Basic.Real.Basic], `Real.instMul` [Mathlib.Basic.Real.Basic], `Real.instNeg` [Mathlib.Basic.Real.Basic], `Real.instZero` [Mathlib.Basic.Real.Basic], `Real.instOne` [Mathlib.Basic.Real.Basic], `Real.instLT` [Mathlib.Basic.Real.Basic], `Real.instLE` [Mathlib.Basic.Real.Basic] |

| file | theorem | tag | axioms |
|---|---|---|---|
| Bridge/Complex.lean | `Bridge.cx_eqv_iff` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_add` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_mul` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_neg` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_zero` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_one` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_I` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_conj` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_surj` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCxQ_bij` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.cx_corr` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/NatInt.lean | `Bridge.natS_eq` | native | none |
| Bridge/NatInt.lean | `Bridge.intR_eq` | native | none |
| Bridge/NatInt.lean | `Bridge.nat_le_eq` | native | none |
| Bridge/NatInt.lean | `Bridge.int_le_eq` | native | none |
| Bridge/Principles.lean | `Bridge.classical3` | bridged (principle C itself) | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.absN_eq` | native | none |
| Bridge/Rat.lean | `Bridge.cop_coprime` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.coprime_cop` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.toRat_ofRat` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.ofRat_toRat` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.toRat_eq_div` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.toRat_normQ` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.toRat_add` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.toRat_mul` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.absN_neg` | native | none |
| Bridge/Rat.lean | `Bridge.toRat_neg` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.toRat_zero` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.toRat_one` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.nn_iff` | bridged (axioms from Lean core definitions) | propext, Quot.sound |
| Bridge/Rat.lean | `Bridge.pz_contra` | native | none |
| Bridge/Rat.lean | `Bridge.pz_sum_zero` | native | none |
| Bridge/Rat.lean | `Bridge.pz_den` | native | none |
| Bridge/Rat.lean | `Bridge.dec_le_true` | native | none |
| Bridge/Rat.lean | `Bridge.dec_lt_true` | native | none |
| Bridge/Rat.lean | `Bridge.dec_lt_false` | native | none |
| Bridge/Rat.lean | `Bridge.pz_of_cross` | native | none |
| Bridge/Rat.lean | `Bridge.chain_le_cross` | native | none |
| Bridge/Rat.lean | `Bridge.blt_false` | native | none |
| Bridge/Rat.lean | `Bridge.le_iff` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.toRat_injective` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.rat_corr` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toRat_sub` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.posE_iff` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.close_iff` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.posE_ofRat` | bridged (axioms from Lean core definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.isCau_of` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.cauchy_of` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.seqOf_ofCau` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.eqv_iff` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_add` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_mul` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_neg` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_zero` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_one` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_surj` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.rpos_iff` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.nonneg_iff` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toRealQ_bij` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.real_corr` | bridged (axioms from Mathlib's definitions) | propext, Classical.choice, Quot.sound |
| Bridge/Transfer.lean | `Bridge.sqrt_exists_mathlib` | bridged-reference | propext, Classical.choice, Quot.sound |
| Bridge/Transfer.lean | `Bridge.cx_sqrt_exists_mathlib` | bridged-reference | propext, Classical.choice, Quot.sound |
| Bridge/Transfer.lean | `Bridge.sqrt_two_mathlib` | bridged-reference | propext, Classical.choice, Quot.sound |
| Bridge/Transfer.lean | `Bridge.sqrt_two_chain` | native (formerly bridged) | none |
| Bridge/Transfer.lean | `Bridge.rat_sqrt_native` | native | none |
| Bridge/Transfer.lean | `Bridge.sqrt_exists` | native (formerly bridged) | none |
| Bridge/Transfer.lean | `Bridge.cx_sqrt_q_native` | native | none |
| Bridge/Transfer.lean | `Bridge.cx_sqrt_approx_native` | native | none |
| Bridge/Transfer.lean | `Bridge.cx_sqrt_exists` | native (formerly bridged) | none |
| Bridge/Transfer.lean | `Bridge.sqrt_roots_agree` | native | none |
| Bridge/Transfer.lean | `Bridge.sqrt_root_eq_real_sqrt` | bridged-reference | propext, Classical.choice, Quot.sound |
| Bridge/Transfer.lean | `Bridge.crSqrt_eq_real_sqrt` | bridged-reference | propext, Classical.choice, Quot.sound |
<!-- /COUNTS -->

## Order for replacing bridged theorems with native ones

Each bridged theorem is split by `tools/status.py` (table above): if the constants of its statement
already carry axioms (Mathlib's `Real`, `Complex`, `CauSeq`, `abs`, Lean core's `Rat.instAdd`,
`Rat.instOfNat`, ...), the theorem inherits them whatever its proof is ("axioms from Mathlib's
definitions"); otherwise the axioms come from its proof only and it is a native target. Procedure for a
target: replace the automatically generated lemmas the proof uses (`eq_def` unfoldings, `simp`,
`decide`, `omega`, `push_cast`, Mathlib order lemmas) by hand proofs over the chain, check
`#print axioms`, retag `[native]` with "Formerly bridged", rerun `status.py`.

Done on 2026-12-06: the three transferred statements `Classical3 → X` (`sqrt_exists`, `sqrt_two_chain`,
`cx_sqrt_exists`, table below), and the correspondences whose statements turned out axiom-free:
`cop_coprime`, `coprime_cop` (core `Nat.gcd` is a fuel recursion `WellFounded.Nat.fix.go`; by induction on
the fuel it is the chain's Euclid, chain lib/NatGcdCore, whereas core's own `Nat.gcd` lemmas, from
`Nat.gcd.eq_def` on, use `Quot.sound`), then `toRat_ofRat`, `ofRat_toRat`, `toRat_injective` (the proof
fields of `toRat`/`ofRat` rebuilt with them), `toRat_neg` (`negQ x` is the reduced fraction (−num, den)),
`le_iff` (both orders are the cross-multiplication test; each branch of core's `Rat.blt` by hand).

| # | bridged theorem (X) | open items that would use it | native route |
|---|---|---|---|
| 1 | `sqrt_exists` (square root of a nonnegative chain real) — **done, switched**: `sqrt_exists` is now native (= chain `LibCRSqrt.cr_sqrt`, 2026-12-06; rational inputs: `rat_sqrt_native`). Agreement checked: `sqrt_roots_agree` (native: any two nonnegative roots are ≈) and `sqrt_root_eq_real_sqrt` / `crSqrt_eq_real_sqrt` (the chain root maps to `Real.sqrt`). The Mathlib proof stays as `sqrt_exists_mathlib` [bridged-reference] | window 4 G3076–G3077 (π/2 as a chain real, cos² + sin² = 1 in the limit: norms √(x² + y²)); window 3 G35b (CxRing, \|u\| = 1 on SU(2)); window 1 P1i-b (b4) (f(r) = c·r^μ on positive Cauchy reals) | bisection with explicit modulus on [0, 1 + x] (lib/IVTBound `ivt_root`, lib/CsRootApprox pattern), y_n² − x → 0 by `CsTailBound`-style tails; NonNeg (not RPos) input handled by the monotone square on rationals |
| 2 | `sqrt_two_chain` (√2 as a chain real) | follows from 1; used as a test value | **done, switched**: `sqrt_two_chain` is now native (= chain `LibRatSqrt.sqrt_two`, 2026-12-06); Mathlib proof kept as `sqrt_two_mathlib` [bridged-reference] |
| 3 | `cx_sqrt_exists` (square roots of chain complex numbers) — **done, switched**: `cx_sqrt_exists` is now native (= chain `LibCxSqrtExact.cx_sqrt`, 2026-12-06: rational approximations of the component sequences, branch ±w_n nearer to w_{n−1} chosen on ℚ, Cauchy by `LibCxBranch3.branch_cauchy`, error → 0 by `LibCxRatErr2`); Mathlib proof kept as `cx_sqrt_exists_mathlib` [bridged-reference]. Earlier steps: `cx_sqrt_q_native` (imaginary part rational), `cx_sqrt_approx_native` | window 3 G35b (eigenvalues of SU(2) matrices: roots of t² − tr·t + 1), window 1 P2' (complex roots of x³ − x − 1 numerically) | the case split on the sign of b (not decidable on Cauchy reals) is avoided by choosing the branch on rational snapshots, where comparison is decidable |
