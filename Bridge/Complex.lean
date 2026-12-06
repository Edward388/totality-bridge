/-
  Bridge/Complex.lean — the chain's complex numbers `LibCxReal.complexQ` (pairs of chain reals,
  equality up to ≈ in each part) and Mathlib's ℂ are the same field.

    toCx z               ⟨toReal z.1, toReal z.2⟩
    cx_eqv_iff           z ≈ w ↔ toCx z = toCx w
    toCx_add/mul/neg…    ring operations correspond; toCx_I, toCx_conj
    CQ, cxIso            the quotient by ≈ and CQ ≃+* ℂ
-/
import Mathlib.Basic.Complex.Basic
import Bridge.Real

namespace Bridge
open LibRat LibCReal LibCxReal

/-- The chain's complex numbers over ℚ (carrier). -/
abbrev CXQ : Type := Cx ratR ratPos

/-- The chain's complex number as a Mathlib complex number. -/
noncomputable def toCx (z : CXQ) : ℂ := ⟨toReal z.1, toReal z.2⟩

/-- [bridged] The chain's ≈ on complex numbers is equality in ℂ. -/
theorem cx_eqv_iff (z w : CXQ) : complexQ.eqv z w ↔ toCx z = toCx w := by
  show realQ.eqv z.1 w.1 ∧ realQ.eqv z.2 w.2 ↔ _
  rw [eqv_iff, eqv_iff, Complex.ext_iff]
  rfl

/-- [bridged] -/
theorem toCx_add (z w : CXQ) : toCx (complexQ.add z w) = toCx z + toCx w :=
  Complex.ext (toReal_add z.1 w.1) (toReal_add z.2 w.2)

/-- [bridged] -/
theorem toCx_mul (z w : CXQ) : toCx (complexQ.mul z w) = toCx z * toCx w := by
  apply Complex.ext
  · show toReal (realQ.add (realQ.mul z.1 w.1) (realQ.neg (realQ.mul z.2 w.2))) = _
    rw [Complex.mul_re, toReal_add, toReal_neg, toReal_mul, toReal_mul, ← sub_eq_add_neg]; rfl
  · show toReal (realQ.add (realQ.mul z.1 w.2) (realQ.mul z.2 w.1)) = _
    rw [Complex.mul_im, toReal_add, toReal_mul, toReal_mul]; rfl

/-- [bridged] -/
theorem toCx_neg (z : CXQ) : toCx (complexQ.neg z) = - toCx z :=
  Complex.ext (toReal_neg z.1) (toReal_neg z.2)

/-- [bridged] -/
theorem toCx_zero : toCx complexQ.zero = 0 := Complex.ext toReal_zero toReal_zero

/-- [bridged] -/
theorem toCx_one : toCx complexQ.one = 1 := Complex.ext toReal_one toReal_zero

/-- [bridged] The chain's imaginary unit is `Complex.I`. -/
theorem toCx_I : toCx (I ratR ratPos ratOF one_ne_zero) = Complex.I := Complex.ext toReal_zero toReal_one

/-- [bridged] The chain's conjugation is complex conjugation. -/
theorem toCx_conj (z : CXQ) : toCx (conj ratR ratPos ratOF one_ne_zero z) = (starRingEnd ℂ) (toCx z) :=
  Complex.ext rfl (toReal_neg z.2)

/-- [bridged] Every complex number comes from a chain complex number. -/
theorem toCx_surj : Function.Surjective toCx := fun c => by
  obtain ⟨x, hx⟩ := toReal_surj c.re
  obtain ⟨y, hy⟩ := toReal_surj c.im
  exact ⟨(x, y), Complex.ext hx hy⟩

/-- The chain's ≈ on complex numbers as a setoid. -/
def cxSetoid : Setoid CXQ := ⟨complexQ.eqv, ⟨complexQ.refl, complexQ.symm, complexQ.trans⟩⟩

/-- The chain's complex numbers modulo ≈. -/
def CQ : Type := Quotient cxSetoid

noncomputable def toCxQ : CQ → ℂ := Quotient.lift toCx fun _ _ h => (cx_eqv_iff _ _).1 h

instance : Add CQ := ⟨Quotient.map₂ complexQ.add fun _ _ h1 _ _ h2 => complexQ.add_congr h1 h2⟩
instance : Mul CQ := ⟨Quotient.map₂ complexQ.mul fun _ _ h1 _ _ h2 => complexQ.mul_congr h1 h2⟩

/-- [bridged] -/
theorem toCxQ_bij : Function.Bijective toCxQ := by
  refine ⟨fun a b h => ?_, fun c => ?_⟩
  · induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound ((cx_eqv_iff _ _).2 h)
  · obtain ⟨z, hz⟩ := toCx_surj c
    exact ⟨Quotient.mk _ z, hz⟩

/-- The chain's complex numbers (mod ≈) and Mathlib's ℂ: a ring isomorphism. -/
noncomputable def cxIso : CQ ≃+* ℂ where
  toEquiv := Equiv.ofBijective toCxQ toCxQ_bij
  map_mul' a b := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact toCx_mul _ _
  map_add' a b := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact toCx_add _ _

/-- [bridged] Summary: `toCx` identifies the chain's complex numbers (up to ≈) with ℂ. -/
theorem cx_corr :
    (∀ z w, complexQ.eqv z w ↔ toCx z = toCx w) ∧ Function.Surjective toCx ∧
    (∀ z w, toCx (complexQ.add z w) = toCx z + toCx w) ∧
    (∀ z w, toCx (complexQ.mul z w) = toCx z * toCx w) ∧
    (∀ z, toCx (complexQ.neg z) = - toCx z) ∧ toCx complexQ.zero = 0 ∧ toCx complexQ.one = 1 ∧
    toCx (I ratR ratPos ratOF one_ne_zero) = Complex.I :=
  ⟨cx_eqv_iff, toCx_surj, toCx_add, toCx_mul, toCx_neg, toCx_zero, toCx_one, toCx_I⟩

end Bridge

#print axioms Bridge.cx_eqv_iff
#print axioms Bridge.toCx_add
#print axioms Bridge.toCx_mul
#print axioms Bridge.toCx_neg
#print axioms Bridge.toCx_zero
#print axioms Bridge.toCx_one
#print axioms Bridge.toCx_I
#print axioms Bridge.toCx_conj
#print axioms Bridge.toCx_surj
#print axioms Bridge.toCxQ_bij
#print axioms Bridge.cx_corr
