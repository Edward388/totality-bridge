/-
  lib/RatSqrt.lean — T46 shared library: square roots of nonnegative rationals as Cauchy reals
  (native version of totality-bridge `Bridge.sqrt_exists` for rational inputs; BRIDGE_STATUS order 1–2).

    sq_ev, sq_at0, sq_at1     the polynomial x² − a: values, sign at 0 and at 1 + a
    rat_sqrt                   a ≥ 0 ⇒ ∃ y, y ≥ 0 (every term) ∧ y · y ≈ a       (bisection, lib/IVTBound)
    sqrt_two                   √2 as a chain real

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IVTBound
import lib.CRealOrd

namespace LibRatSqrt
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCxPoly LibRat LibCRealOrd

section Gen
variable {R : Type} (K : CRing R)

/-- The coefficient list of x² − a. -/
def sqP (a : R) : List R := [K.neg a, K.zero, K.one]

theorem sq_ev (a x : R) : LibPoly.ev K (sqP K a) x = K.add (K.mul x x) (K.neg a) := by
  show K.add (K.neg a) (K.mul x (K.add K.zero (K.mul x (K.add K.one (K.mul x K.zero))))) = _
  lib_ring

theorem sq_at0 (a : R) : K.neg (LibPoly.ev K (sqP K a) K.zero) = a := by
  rw [sq_ev]; lib_ring

theorem sq_at1 (a : R) :
    LibPoly.ev K (sqP K a) (K.add K.one a) = K.add (K.add K.one a) (K.mul a a) := by
  rw [sq_ev]; lib_ring

theorem sub_one_a (a : R) : sub K (K.add K.one a) K.zero = K.add K.one a := by unfold sub; lib_ring

theorem sub_neg_e (x e : R) : sub K x (K.neg e) = K.add x e := by unfold sub; lib_ring

theorem sub_zero' (x : R) : sub K x K.zero = x := by unfold sub; lib_ring

theorem mul_split (x v a : R) (h : v = K.add (K.mul x x) (K.neg a)) : K.mul x x = K.add v a := by
  rw [h]; lib_ring

end Gen

/-- **Square roots of nonnegative rationals.** -/
theorem rat_sqrt (a : Q) (ha : ratPos.nn a) :
    ∃ y : CR ratR ratPos, NonNeg ratR ratPos y ∧ realQ.eqv (realQ.mul y y) (ofR ratR ratPos a) := by
  have h1 : ratPos.nn (ratR.add ratR.one a) := ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) ha
  have hab : ratPos.nn (sub ratR (ratR.add ratR.one a) ratR.zero) := by rw [sub_one_a]; exact h1
  have hfa : ratPos.nn (ratR.neg (LibPoly.ev ratR (sqP ratR a) ratR.zero)) := by rw [sq_at0]; exact ha
  have hfb : ratPos.nn (LibPoly.ev ratR (sqP ratR a) (ratR.add ratR.one a)) := by
    rw [sq_at1]; exact ratPos.nn_add _ _ h1 (ratPos.nn_sq a)
  obtain ⟨y, hE, hin⟩ := LibIVTBound.ivt_root_in ratR ratPos ratOF LibRat.one_ne_zero LibIVTRoot.sgnQ
    LibIVTRoot.sgnQ_t LibIVTRoot.sgnQ_f (sqP ratR a) LibRatArch.rat_arch ratR.zero (ratR.add ratR.one a) hab hfa hfb
  have hy : ∀ n, ratPos.nn (y.1 n) := fun n => by
    have := (hin n).1
    unfold le at this; rw [sub_zero'] at this; exact this
  refine ⟨y, fun e he => ⟨0, fun n _ => ?_⟩, ?_⟩
  · unfold le; rw [sub_neg_e]; exact ratPos.nn_add _ _ (hy n) he.1
  · let E := evS realQ ((sqP ratR a).map (ofR ratR ratPos)) y
    have hpt : realQ.eqv (realQ.mul y y) (realQ.add E (ofR ratR ratPos a)) :=
      eqv_of_pt ratR ratPos fun n => by
        show ratR.mul (y.1 n) (y.1 n) = ratR.add (E.1 n) a
        apply mul_split
        show (evS (crR ratR ratPos ratOF LibRat.one_ne_zero) ((sqP ratR a).map (ofR ratR ratPos)) y).1 n = _
        rw [ev_ofR, sq_ev]
    have h2 : realQ.eqv (realQ.add E (ofR ratR ratPos a)) (realQ.add realQ.zero (ofR ratR ratPos a)) :=
      realQ.add_congr hE (realQ.refl _)
    exact realQ.trans hpt (realQ.trans h2 (realQ.zero_add _))

/-- **√2 as a chain real.** -/
theorem sqrt_two : ∃ y : CR ratR ratPos, NonNeg ratR ratPos y ∧
    realQ.eqv (realQ.mul y y) (realQ.add realQ.one realQ.one) := by
  obtain ⟨y, h1, h2⟩ := rat_sqrt (ratR.add ratR.one ratR.one)
    (ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) (LibOF.nn_one ratR ratPos))
  exact ⟨y, h1, realQ.trans h2 (realQ.symm (ofR_add ratR ratPos ratOF LibRat.one_ne_zero _ _))⟩

end LibRatSqrt

#print axioms LibRatSqrt.sq_ev
#print axioms LibRatSqrt.sq_at0
#print axioms LibRatSqrt.sq_at1
#print axioms LibRatSqrt.sub_one_a
#print axioms LibRatSqrt.sub_neg_e
#print axioms LibRatSqrt.sub_zero'
#print axioms LibRatSqrt.mul_split
#print axioms LibRatSqrt.rat_sqrt
#print axioms LibRatSqrt.sqrt_two
