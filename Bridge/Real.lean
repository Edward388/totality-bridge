/-
  Bridge/Real.lean — the chain's Cauchy reals over ℚ (`LibCReal.realQ`, equality up to ≈) and
  Mathlib's ℝ are the same ordered field.

    toReal x              Real.mk of the sequence (toRat (x n))
    eqv_iff               x ≈ y  ↔ toReal x = toReal y
    toReal_add/mul/neg…   ring operations correspond
    toReal_surj           every real number is some toReal x
    rpos_iff, nonneg_iff  the chain's RPos / NonNeg are 0 < · / 0 ≤ · on ℝ
    RQ, realIso           the quotient of the chain's reals by ≈, and RQ ≃+*o ℝ
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Bridge.Rat
import lib.CRealOrd

namespace Bridge
open LibRat LibCReal LibCauchy LibCRealOrd

/-- The chain's Cauchy reals over ℚ (carrier). -/
abbrev CRQ : Type := CR ratR ratPos

/-! ## Rational helpers -/

/-- [bridged] -/
theorem toRat_sub (a b : Q) : toRat (LibRing.sub ratR a b) = toRat a - toRat b := by
  show toRat (ratR.add a (ratR.neg b)) = _
  rw [toRat_add, toRat_neg, sub_eq_add_neg]

/-- [bridged] -/
theorem posE_iff (e : Q) : PosE ratR ratPos e ↔ 0 < toRat e := by
  unfold PosE
  rw [nn_iff, lt_iff_le_and_ne]
  refine and_congr Iff.rfl (not_congr ?_)
  constructor
  · intro h; rw [h, toRat_zero]
  · intro h; exact toRat_injective (h.symm.trans toRat_zero.symm)

/-- [bridged] -/
theorem close_iff (e a b : Q) : Close ratR ratPos e a b ↔ |toRat a - toRat b| ≤ toRat e := by
  unfold Close
  rw [le_iff, le_iff, toRat_sub, toRat_sub, abs_sub_le_iff]

/-- [bridged] -/
theorem posE_ofRat {ε : ℚ} (h : 0 < ε) : PosE ratR ratPos (ofRat ε) := (posE_iff _).2 h

/-! ## Cauchy sequences -/

/-- [bridged] Chain-Cauchy sequences are Mathlib-Cauchy. -/
theorem isCau_of {s : ℕ → Q} (h : Cauchy ratR ratPos s) : IsCauSeq abs (fun n => toRat (s n)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ofRat (ε / 2)) (posE_ofRat (half_pos hε))
  refine ⟨N, fun j hj => ?_⟩
  have := (close_iff _ _ _).1 (hN j N hj (le_refl N))
  rw [toRat_ofRat] at this
  linarith

/-- [bridged] Mathlib-Cauchy sequences are chain-Cauchy. -/
theorem cauchy_of {f : ℕ → ℚ} (h : IsCauSeq abs f) : Cauchy ratR ratPos (fun n => ofRat (f n)) := by
  intro e he
  obtain ⟨i, hi⟩ := h.cauchy₂ ((posE_iff e).1 he)
  exact ⟨i, fun m n hm hn => (close_iff _ _ _).2 (le_of_lt (hi m hm n hn))⟩

/-- The Mathlib Cauchy sequence of a chain real. -/
def seqOf (x : CRQ) : CauSeq ℚ abs := ⟨fun n => toRat (x.1 n), isCau_of x.2⟩

/-- The chain's real as a Mathlib real. -/
noncomputable def toReal (x : CRQ) : ℝ := Real.mk (seqOf x)

/-- A Mathlib real's Cauchy sequence as a chain real. -/
def ofCau (f : CauSeq ℚ abs) : CRQ := ⟨fun n => ofRat (f n), cauchy_of f.2⟩

/-- [bridged] -/
theorem seqOf_ofCau (f : CauSeq ℚ abs) : seqOf (ofCau f) = f := CauSeq.ext fun _ => rfl

/-! ## Equality, operations -/

/-- [bridged] The chain's ≈ is equality in ℝ. -/
theorem eqv_iff (x y : CRQ) : realQ.eqv x y ↔ toReal x = toReal y := by
  unfold toReal
  rw [Real.mk_eq]
  show Eqv ratR ratPos x.1 y.1 ↔ CauSeq.LimZero (seqOf x - seqOf y)
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ofRat (ε / 2)) (posE_ofRat (half_pos hε))
    refine ⟨N, fun j hj => ?_⟩
    have := (close_iff _ _ _).1 (hN j hj)
    rw [toRat_ofRat] at this
    rw [sub_apply]
    exact lt_of_le_of_lt this (half_lt_self hε)
  · intro h e he
    obtain ⟨N, hN⟩ := h _ ((posE_iff e).1 he)
    refine ⟨N, fun n hn => (close_iff _ _ _).2 (le_of_lt ?_)⟩
    have := hN n hn
    rwa [sub_apply] at this

/-- [bridged] -/
theorem toReal_add (x y : CRQ) : toReal (realQ.add x y) = toReal x + toReal y := by
  unfold toReal; rw [← Real.mk_add]
  exact congrArg Real.mk (CauSeq.ext fun n => toRat_add (x.1 n) (y.1 n))

/-- [bridged] -/
theorem toReal_mul (x y : CRQ) : toReal (realQ.mul x y) = toReal x * toReal y := by
  unfold toReal; rw [← Real.mk_mul]
  exact congrArg Real.mk (CauSeq.ext fun n => toRat_mul (x.1 n) (y.1 n))

/-- [bridged] -/
theorem toReal_neg (x : CRQ) : toReal (realQ.neg x) = - toReal x := by
  unfold toReal; rw [← Real.mk_neg]
  exact congrArg Real.mk (CauSeq.ext fun n => toRat_neg (x.1 n))

/-- [bridged] -/
theorem toReal_zero : toReal realQ.zero = 0 := by
  unfold toReal; rw [← Real.mk_zero]
  exact congrArg Real.mk (CauSeq.ext fun _ => toRat_zero)

/-- [bridged] -/
theorem toReal_one : toReal realQ.one = 1 := by
  unfold toReal; rw [← Real.mk_one]
  exact congrArg Real.mk (CauSeq.ext fun _ => toRat_one)

/-- [bridged] Every real number comes from a chain real. -/
theorem toReal_surj : Function.Surjective toReal := fun r =>
  Real.ind_mk (C := fun r => ∃ x, toReal x = r) r fun f => ⟨ofCau f, by unfold toReal; rw [seqOf_ofCau]⟩

/-! ## Order -/

/-- [bridged] The chain's positivity is `0 < ·` on ℝ. -/
theorem rpos_iff (x : CRQ) : RPos ratR ratPos x ↔ 0 < toReal x := by
  unfold toReal
  rw [Real.mk_pos]
  constructor
  · rintro ⟨e, he, N, hN⟩
    refine ⟨toRat e, (posE_iff e).1 he, N, fun j hj => ?_⟩
    exact (le_iff _ _).1 (hN j hj)
  · rintro ⟨K, hK, N, hN⟩
    refine ⟨ofRat K, posE_ofRat hK, N, fun j hj => (le_iff _ _).2 ?_⟩
    rw [toRat_ofRat]; exact hN j hj

/-- [bridged] The chain's nonnegativity is `0 ≤ ·` on ℝ. -/
theorem nonneg_iff (x : CRQ) : NonNeg ratR ratPos x ↔ 0 ≤ toReal x := by
  unfold toReal
  constructor
  · intro h
    by_contra hlt
    replace hlt := not_le.1 hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq : (0 : ℚ) < -q := by exact_mod_cast (neg_pos.2 hq2)
    obtain ⟨N, hN⟩ := h (ofRat (-q)) (posE_ofRat hq)
    have : (q : ℝ) ≤ Real.mk (seqOf x) := by
      apply Real.le_mk_of_forall_le
      refine ⟨N, fun j hj => ?_⟩
      have := (le_iff _ _).1 (hN j hj)
      rw [toRat_neg, toRat_ofRat, neg_neg] at this
      exact_mod_cast this
    exact absurd hq1 (not_lt.2 this)
  · intro h e he
    have hε := (posE_iff e).1 he
    obtain ⟨i, hi⟩ := (seqOf x).cauchy₂ (half_pos hε)
    refine ⟨i, fun n hn => (le_iff _ _).2 ?_⟩
    rw [toRat_neg]
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hb : Real.mk (seqOf x) ≤ ((-(toRat e / 2) : ℚ) : ℝ) := by
      apply Real.mk_le_of_forall_le
      refine ⟨i, fun k hk => ?_⟩
      have h1 := hi k hk n hn
      have h2 : seqOf x k < seqOf x n + toRat e / 2 := by
        have := (abs_lt.1 h1).2; linarith
      have h3 : seqOf x n < - toRat e := hlt
      exact_mod_cast (by linarith : seqOf x k ≤ -(toRat e / 2))
    have : ((-(toRat e / 2) : ℚ) : ℝ) < 0 := by exact_mod_cast (by linarith : -(toRat e / 2) < 0)
    linarith

/-! ## The quotient and the isomorphism -/

/-- The chain's ≈ as a setoid. -/
def realSetoid : Setoid CRQ := ⟨realQ.eqv, ⟨realQ.refl, realQ.symm, realQ.trans⟩⟩

/-- The chain's reals modulo ≈. -/
def RQ : Type := Quotient realSetoid

/-- The quotient map to ℝ. -/
noncomputable def toRealQ : RQ → ℝ := Quotient.lift toReal fun _ _ h => (eqv_iff _ _).1 h

instance : Add RQ := ⟨Quotient.map₂ realQ.add fun _ _ h1 _ _ h2 => realQ.add_congr h1 h2⟩
instance : Mul RQ := ⟨Quotient.map₂ realQ.mul fun _ _ h1 _ _ h2 => realQ.mul_congr h1 h2⟩
/-- `x ≤ y` iff `y − x` is nonnegative in the chain's sense. -/
instance : LE RQ := ⟨fun a b => Quotient.liftOn₂ a b (fun x y => NonNeg ratR ratPos (realQ.add y (realQ.neg x)))
  fun x y x' y' hx hy => by
    apply propext
    rw [nonneg_iff, nonneg_iff, toReal_add, toReal_add, toReal_neg, toReal_neg,
      (eqv_iff _ _).1 hx, (eqv_iff _ _).1 hy]⟩

/-- [bridged] -/
theorem toRealQ_bij : Function.Bijective toRealQ := by
  refine ⟨fun a b h => ?_, fun r => ?_⟩
  · induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound ((eqv_iff _ _).2 h)
  · obtain ⟨x, hx⟩ := toReal_surj r
    exact ⟨Quotient.mk _ x, hx⟩

/-- The chain's reals (mod ≈) and Mathlib's ℝ: an order-preserving ring isomorphism. -/
noncomputable def realIso : RQ ≃+*o ℝ where
  toEquiv := Equiv.ofBijective toRealQ toRealQ_bij
  map_mul' a b := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact toReal_mul _ _
  map_add' a b := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact toReal_add _ _
  map_le_map_iff' {a b} := by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    show toReal _ ≤ toReal _ ↔ NonNeg ratR ratPos _
    rw [nonneg_iff, toReal_add, toReal_neg, ← sub_eq_add_neg, sub_nonneg]

/-- [bridged] Summary: `toReal` identifies the chain's reals (up to ≈) with ℝ, with operations and order. -/
theorem real_corr :
    (∀ x y, realQ.eqv x y ↔ toReal x = toReal y) ∧ Function.Surjective toReal ∧
    (∀ x y, toReal (realQ.add x y) = toReal x + toReal y) ∧
    (∀ x y, toReal (realQ.mul x y) = toReal x * toReal y) ∧
    (∀ x, toReal (realQ.neg x) = - toReal x) ∧ toReal realQ.zero = 0 ∧ toReal realQ.one = 1 ∧
    (∀ x, RPos ratR ratPos x ↔ 0 < toReal x) ∧ (∀ x, NonNeg ratR ratPos x ↔ 0 ≤ toReal x) :=
  ⟨eqv_iff, toReal_surj, toReal_add, toReal_mul, toReal_neg, toReal_zero, toReal_one, rpos_iff, nonneg_iff⟩

end Bridge

#print axioms Bridge.toRat_sub
#print axioms Bridge.posE_iff
#print axioms Bridge.close_iff
#print axioms Bridge.posE_ofRat
#print axioms Bridge.isCau_of
#print axioms Bridge.cauchy_of
#print axioms Bridge.seqOf_ofCau
#print axioms Bridge.eqv_iff
#print axioms Bridge.toReal_add
#print axioms Bridge.toReal_mul
#print axioms Bridge.toReal_neg
#print axioms Bridge.toReal_zero
#print axioms Bridge.toReal_one
#print axioms Bridge.toReal_surj
#print axioms Bridge.rpos_iff
#print axioms Bridge.nonneg_iff
#print axioms Bridge.toRealQ_bij
#print axioms Bridge.real_corr
