# BRIDGE_STATUS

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
| bridged-reference | Bridge/ (Mathlib proof kept only as a cross-check of a native theorem) | 5 |
| native | Bridge/ (no axioms) | 29 |
| of which converted bridged -> native | Bridge/ | 10 |
| native | chain/ (copies of the chain modules used here) | 608 |

| file | theorem | tag | axioms |
|---|---|---|---|
| Bridge/Complex.lean | `Bridge.cx_eqv_iff` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_add` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_mul` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_neg` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_zero` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_one` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_I` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_conj` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCx_surj` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.toCxQ_bij` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Complex.lean | `Bridge.cx_corr` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/NatInt.lean | `Bridge.natS_eq` | native | none |
| Bridge/NatInt.lean | `Bridge.intR_eq` | native | none |
| Bridge/NatInt.lean | `Bridge.nat_le_eq` | native | none |
| Bridge/NatInt.lean | `Bridge.int_le_eq` | native | none |
| Bridge/Principles.lean | `Bridge.classical3` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.absN_eq` | native | none |
| Bridge/Rat.lean | `Bridge.cop_coprime` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.coprime_cop` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.toRat_ofRat` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.ofRat_toRat` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.toRat_eq_div` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.toRat_normQ` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.toRat_add` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.toRat_mul` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.absN_neg` | native | none |
| Bridge/Rat.lean | `Bridge.toRat_neg` | native (formerly bridged) | none |
| Bridge/Rat.lean | `Bridge.toRat_zero` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.toRat_one` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Rat.lean | `Bridge.nn_iff` | bridged | propext, Quot.sound |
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
| Bridge/Rat.lean | `Bridge.rat_corr` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toRat_sub` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.posE_iff` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.close_iff` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.posE_ofRat` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.isCau_of` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.cauchy_of` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.seqOf_ofCau` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.eqv_iff` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_add` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_mul` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_neg` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_zero` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_one` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toReal_surj` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.rpos_iff` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.nonneg_iff` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.toRealQ_bij` | bridged | propext, Classical.choice, Quot.sound |
| Bridge/Real.lean | `Bridge.real_corr` | bridged | propext, Classical.choice, Quot.sound |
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

The correspondence theorems (`toRat_*`, `toReal_*`, `toCx_*`, `eqv_iff`, `*_corr`, …) mention Mathlib's
ℚ, ℝ, ℂ in their statements, so they stay bridged by nature. What can become native is the chain-side
statement X of a transferred theorem `Classical3 → X`: X is then proved in the chain (Lean core only,
no axioms) and the bridged proof is kept as a cross-check. Order: theorems that open items of the
chain's windows would use come first.

All three transferred statements `Classical3 → X` (`sqrt_exists`, `sqrt_two_chain`, `cx_sqrt_exists`) are now
native (2026-12-06). The remaining bridged theorems are correspondences, plus `classical3` itself. Among them
`cop_coprime` / `coprime_cop` speak only of ℕ, but through `Nat.Coprime a b = (Nat.gcd a b = 1)`; `Nat.gcd` is
defined by well-founded recursion and already its unfolding lemma `Nat.gcd.eq_def` depends on `Quot.sound`
in Lean core, so these two stay bridged as well (the chain's own gcd, `LibGcdF.gcd` with `gcd_spec`, is
native).

| # | bridged theorem (X) | open items that would use it | native route |
|---|---|---|---|
| 1 | `sqrt_exists` (square root of a nonnegative chain real) — **done, switched**: `sqrt_exists` is now native (= chain `LibCRSqrt.cr_sqrt`, 2026-12-06; rational inputs: `rat_sqrt_native`). Agreement checked: `sqrt_roots_agree` (native: any two nonnegative roots are ≈) and `sqrt_root_eq_real_sqrt` / `crSqrt_eq_real_sqrt` (the chain root maps to `Real.sqrt`). The Mathlib proof stays as `sqrt_exists_mathlib` [bridged-reference] | window 4 G3076–G3077 (π/2 as a chain real, cos² + sin² = 1 in the limit: norms √(x² + y²)); window 3 G35b (CxRing, \|u\| = 1 on SU(2)); window 1 P1i-b (b4) (f(r) = c·r^μ on positive Cauchy reals) | bisection with explicit modulus on [0, 1 + x] (lib/IVTBound `ivt_root`, lib/CsRootApprox pattern), y_n² − x → 0 by `CsTailBound`-style tails; NonNeg (not RPos) input handled by the monotone square on rationals |
| 2 | `sqrt_two_chain` (√2 as a chain real) | follows from 1; used as a test value | **done, switched**: `sqrt_two_chain` is now native (= chain `LibRatSqrt.sqrt_two`, 2026-12-06); Mathlib proof kept as `sqrt_two_mathlib` [bridged-reference] |
| 3 | `cx_sqrt_exists` (square roots of chain complex numbers) — **done, switched**: `cx_sqrt_exists` is now native (= chain `LibCxSqrtExact.cx_sqrt`, 2026-12-06: rational approximations of the component sequences, branch ±w_n nearer to w_{n−1} chosen on ℚ, Cauchy by `LibCxBranch3.branch_cauchy`, error → 0 by `LibCxRatErr2`); Mathlib proof kept as `cx_sqrt_exists_mathlib` [bridged-reference]. Earlier steps: `cx_sqrt_q_native` (imaginary part rational), `cx_sqrt_approx_native` | window 3 G35b (eigenvalues of SU(2) matrices: roots of t² − tr·t + 1), window 1 P2' (complex roots of x³ − x − 1 numerically) | the case split on the sign of b (not decidable on Cauchy reals) is avoided by choosing the branch on rational snapshots, where comparison is decidable |
