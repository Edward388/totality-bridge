/-
  Bridge/Transfer.lean — Mathlib theorems moved to the chain's number systems through the
  correspondences of Bridge.Real and Bridge.Complex. Each is stated in the form "C → X":
  C = `Classical3` (the principles Mathlib's proofs rest on; AXIOM_SOURCES AS-LEM, AS-AC, AS-PE,
  AS-QUOT), X = a statement about the chain's own reals / complex numbers only.

    sqrt_exists      every nonnegative chain real has a nonnegative chain square root (Real.sqrt)
    cx_sqrt_exists   every chain complex number has a chain square root (ℂ algebraically closed)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Bridge.Complex
import Bridge.Principles
import lib.RatSqrt
import lib.CRSqrt
import lib.CxSqrtQ
import lib.CxSqrtApprox

namespace Bridge
open LibRat LibCReal LibCxReal LibCRealOrd

/-- [bridged] Square roots of the chain's nonnegative reals (from Mathlib's `Real.sqrt`).
The statement mentions only chain notions (NonNeg, ≈, realQ.mul).
principle: AXIOM_SOURCES#AS-LEM, AXIOM_SOURCES#AS-AC, AXIOM_SOURCES#AS-PE, AXIOM_SOURCES#AS-QUOT -/
theorem sqrt_exists (_ : Classical3) (x : CRQ) (hx : NonNeg ratR ratPos x) :
    ∃ y : CRQ, NonNeg ratR ratPos y ∧ realQ.eqv (realQ.mul y y) x := by
  have h0 := (nonneg_iff x).1 hx
  obtain ⟨y, hy⟩ := toReal_surj (Real.sqrt (toReal x))
  refine ⟨y, (nonneg_iff y).2 (hy ▸ Real.sqrt_nonneg _), (eqv_iff _ _).2 ?_⟩
  rw [toReal_mul, hy, Real.mul_self_sqrt h0]

/-- [bridged] Square roots of the chain's complex numbers (ℂ is algebraically closed).
principle: AXIOM_SOURCES#AS-LEM, AXIOM_SOURCES#AS-AC, AXIOM_SOURCES#AS-PE, AXIOM_SOURCES#AS-QUOT -/
theorem cx_sqrt_exists (_ : Classical3) (z : CXQ) : ∃ w : CXQ, complexQ.eqv (complexQ.mul w w) z := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (toCx z) (n := 2) (by norm_num)
  obtain ⟨w, hw⟩ := toCx_surj c
  refine ⟨w, (cx_eqv_iff _ _).2 ?_⟩
  rw [toCx_mul, hw, ← hc, sq]

/-- [bridged] Example of use: with the classical principles supplied by Lean's axioms. -/
theorem sqrt_two_chain : ∃ y : CRQ, NonNeg ratR ratPos y ∧
    realQ.eqv (realQ.mul y y) (realQ.add realQ.one realQ.one) := by
  apply sqrt_exists classical3
  rw [nonneg_iff, toReal_add, toReal_one]; norm_num

/-- [native] √2 as a chain real, proved in the chain itself (lib/RatSqrt, bisection): the native
replacement of `sqrt_two_chain`; same statement, no hypothesis, no axioms. -/
theorem sqrt_two_native : ∃ y : CRQ, NonNeg ratR ratPos y ∧
    realQ.eqv (realQ.mul y y) (realQ.add realQ.one realQ.one) :=
  LibRatSqrt.sqrt_two

/-- [native] Square roots of nonnegative rationals, proved in the chain (lib/RatSqrt): the native
replacement of `sqrt_exists` on rational inputs. -/
theorem rat_sqrt_native (a : Q) (ha : ratPos.nn a) :
    ∃ y : CRQ, NonNeg ratR ratPos y ∧ realQ.eqv (realQ.mul y y) (ofR ratR ratPos a) :=
  LibRatSqrt.rat_sqrt a ha

/-- [native] Square roots of the chain's nonnegative reals, proved in the chain itself (lib/CRSqrt:
the diagonal of bisection square roots of max(x_n, 0)): the native replacement of `sqrt_exists`;
same conclusion, no hypothesis C, no axioms. -/
theorem sqrt_exists_native (x : CRQ) (hx : NonNeg ratR ratPos x) :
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

end Bridge

#print axioms Bridge.sqrt_exists
#print axioms Bridge.cx_sqrt_exists
#print axioms Bridge.sqrt_two_chain
#print axioms Bridge.sqrt_two_native
#print axioms Bridge.rat_sqrt_native
#print axioms Bridge.sqrt_exists_native
#print axioms Bridge.cx_sqrt_q_native
#print axioms Bridge.cx_sqrt_approx_native
