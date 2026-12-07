/-
  Bridge/Transfer.lean — Mathlib theorems moved to the chain's number systems through the
  correspondences of Bridge.Real and Bridge.Complex. Each is stated in the form "C → X":
  C = `Classical3` (the principles Mathlib's proofs rest on; AXIOM_SOURCES AS-LEM, AS-AC, AS-PE,
  AS-QUOT), X = a statement about the chain's own reals / complex numbers only.

    sqrt_exists      every nonnegative chain real has a nonnegative chain square root
                     (native since 2026-12-06; Mathlib proof kept as sqrt_exists_mathlib, [bridged-reference])
    cx_sqrt_exists   every chain complex number has a chain square root (ℂ algebraically closed)
                     (native since 2026-12-06; Mathlib proof kept as cx_sqrt_exists_mathlib, [bridged-reference])
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Bridge.Complex
import Bridge.Principles
import lib.RatSqrt
import lib.CRSqrt
import lib.CxSqrtQ
import lib.CxSqrtApprox
import lib.SqrtData
import lib.CxSqrtExact

namespace Bridge
open LibRat LibCReal LibCxReal LibCRealOrd

/-- [bridged-reference] Square roots of the chain's nonnegative reals, through Mathlib's `Real.sqrt`.
Kept as a cross-check of the native `sqrt_exists` (same conclusion); see `sqrt_root_eq_real_sqrt`.
native: sqrt_exists
principle: AXIOM_SOURCES#AS-LEM, AXIOM_SOURCES#AS-AC, AXIOM_SOURCES#AS-PE, AXIOM_SOURCES#AS-QUOT -/
theorem sqrt_exists_mathlib (_ : Classical3) (x : CRQ) (hx : NonNeg ratR ratPos x) :
    ∃ y : CRQ, NonNeg ratR ratPos y ∧ realQ.eqv (realQ.mul y y) x := by
  have h0 := (nonneg_iff x).1 hx
  obtain ⟨y, hy⟩ := toReal_surj (Real.sqrt (toReal x))
  refine ⟨y, (nonneg_iff y).2 (hy ▸ Real.sqrt_nonneg _), (eqv_iff _ _).2 ?_⟩
  rw [toReal_mul, hy, Real.mul_self_sqrt h0]

/-- [bridged-reference] Square roots of the chain's complex numbers (ℂ is algebraically closed),
through Mathlib. Kept as a cross-check of the native `cx_sqrt_exists` (same conclusion).
native: cx_sqrt_exists
principle: AXIOM_SOURCES#AS-LEM, AXIOM_SOURCES#AS-AC, AXIOM_SOURCES#AS-PE, AXIOM_SOURCES#AS-QUOT -/
theorem cx_sqrt_exists_mathlib (_ : Classical3) (z : CXQ) : ∃ w : CXQ, complexQ.eqv (complexQ.mul w w) z := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (toCx z) (n := 2) (by norm_num)
  obtain ⟨w, hw⟩ := toCx_surj c
  refine ⟨w, (cx_eqv_iff _ _).2 ?_⟩
  rw [toCx_mul, hw, ← hc, sq]

/-- [bridged-reference] √2 through Mathlib, with the classical principles supplied by Lean's axioms.
Kept as a cross-check of the native `sqrt_two_chain`.
native: sqrt_two_chain -/
theorem sqrt_two_mathlib : ∃ y : CRQ, NonNeg ratR ratPos y ∧
    realQ.eqv (realQ.mul y y) (realQ.add realQ.one realQ.one) := by
  apply sqrt_exists_mathlib classical3
  rw [nonneg_iff, toReal_add, toReal_one]; norm_num

/-- [native] √2 as a chain real, proved in the chain itself (lib/RatSqrt, bisection); no axioms.
(Formerly bridged; the Mathlib proof is kept as `sqrt_two_mathlib`.) -/
theorem sqrt_two_chain : ∃ y : CRQ, NonNeg ratR ratPos y ∧
    realQ.eqv (realQ.mul y y) (realQ.add realQ.one realQ.one) :=
  LibRatSqrt.sqrt_two

/-- [native] Square roots of nonnegative rationals, proved in the chain (lib/RatSqrt): the native
replacement of `sqrt_exists` on rational inputs. -/
theorem rat_sqrt_native (a : Q) (ha : ratPos.nn a) :
    ∃ y : CRQ, NonNeg ratR ratPos y ∧ realQ.eqv (realQ.mul y y) (ofR ratR ratPos a) :=
  LibRatSqrt.rat_sqrt a ha

/-- [native] Square roots of the chain's nonnegative reals, proved in the chain itself (lib/CRSqrt:
the diagonal of bisection square roots of max(x_n, 0)); no hypothesis C, no axioms.
(Formerly bridged as `Classical3 → X`; the Mathlib proof is kept as `sqrt_exists_mathlib`.) -/
theorem sqrt_exists (x : CRQ) (hx : NonNeg ratR ratPos x) :
    ∃ y : CRQ, NonNeg ratR ratPos y ∧ realQ.eqv (realQ.mul y y) x :=
  LibCRSqrt.cr_sqrt x hx

/-- [native] Square roots of chain complex numbers a + b i with b rational, proved in the chain
(lib/CxSqrtQ: w = (√((r + a)/2), ±√((r − a)/2)), r = √(a² + b²), the sign of b decided on ℚ):
the native replacement of `cx_sqrt_exists` on this class; no hypothesis, no axioms. -/
theorem cx_sqrt_q_native (a : CRQ) (b : Q) :
    ∃ w : CXQ, complexQ.eqv (complexQ.mul w w) (a, ofR ratR ratPos b) :=
  LibCxSqrtQ.cx_sqrt_q a b

/-- [native] Approximate square roots of every chain complex number (lib/CxSqrtApprox): exact real
part, imaginary part within any e > 0; the native step toward `cx_sqrt_exists` for general z. -/
theorem cx_sqrt_approx_native (z : CXQ) (e : Q) (he : LibCauchy.PosE ratR ratPos e) :
    ∃ w : CXQ, realQ.eqv (complexQ.mul w w).1 z.1 ∧
      ∃ N, ∀ n, N ≤ n → LibCauchy.Close ratR ratPos e ((complexQ.mul w w).2.1 n) (z.2.1 n) :=
  LibCxSqrtApprox.cx_sqrt_approx z e he

/-- [native] Square roots of every chain complex number, proved in the chain itself
(lib/CxSqrtExact: rational approximations w_n of the component sequences, the branch ±w_n nearer
to w_{n-1} chosen on ℚ, Cauchy by lib/CxBranch3, error → 0 by lib/CxRatErr2); no hypothesis C,
no axioms. (Formerly bridged as `Classical3 → X`; the Mathlib proof is kept as
`cx_sqrt_exists_mathlib`.) -/
theorem cx_sqrt_exists (z : CXQ) : ∃ w : CXQ, complexQ.eqv (complexQ.mul w w) z :=
  LibCxSqrtExact.cx_sqrt z

/-- [native] The native and the Mathlib square roots agree: any two nonnegative chain square roots
of x are ≈ (lib/SqUniq). In particular the roots given by `sqrt_exists` and `sqrt_exists_mathlib`. -/
theorem sqrt_roots_agree (x y₁ y₂ : CRQ) (h₁ : NonNeg ratR ratPos y₁) (h₂ : NonNeg ratR ratPos y₂)
    (e₁ : realQ.eqv (realQ.mul y₁ y₁) x) (e₂ : realQ.eqv (realQ.mul y₂ y₂) x) : realQ.eqv y₁ y₂ :=
  LibSqUniq.sq_uniq y₁ y₂ h₁ h₂ (realQ.trans e₁ (realQ.symm e₂))

/-- [bridged-reference] Cross-check against Mathlib: every nonnegative chain square root of x
(e.g. the one of the native `sqrt_exists`) is sent by `toReal` to `Real.sqrt (toReal x)`. -/
theorem sqrt_root_eq_real_sqrt (x y : CRQ) (hy : NonNeg ratR ratPos y) (e : realQ.eqv (realQ.mul y y) x) :
    toReal y = Real.sqrt (toReal x) := by
  have h0 := (nonneg_iff y).1 hy
  have h2 : toReal y * toReal y = toReal x := by rw [← toReal_mul]; exact (eqv_iff _ _).1 e
  rw [← h2, Real.sqrt_mul_self h0]

/-- [bridged-reference] The data square root of the chain (lib/SqrtData `crSqrt`) is Mathlib's `Real.sqrt`. -/
theorem crSqrt_eq_real_sqrt (x : CRQ) (hx : NonNeg ratR ratPos x) :
    toReal (LibSqrtData.crSqrt x) = Real.sqrt (toReal x) :=
  sqrt_root_eq_real_sqrt x _ (LibSqrtData.crSqrt_nn x) (LibSqrtData.crSqrt_sq x hx)

end Bridge

#print axioms Bridge.sqrt_exists_mathlib
#print axioms Bridge.sqrt_exists
#print axioms Bridge.cx_sqrt_exists_mathlib
#print axioms Bridge.cx_sqrt_exists
#print axioms Bridge.sqrt_two_mathlib
#print axioms Bridge.sqrt_two_chain
#print axioms Bridge.rat_sqrt_native
#print axioms Bridge.cx_sqrt_q_native
#print axioms Bridge.cx_sqrt_approx_native
#print axioms Bridge.sqrt_roots_agree
#print axioms Bridge.sqrt_root_eq_real_sqrt
#print axioms Bridge.crSqrt_eq_real_sqrt
