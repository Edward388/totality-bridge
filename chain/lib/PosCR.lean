/-
  lib/PosCR.lean — T46 shared library: max(a, 0) for Cauchy reals and |a| ≥ ±a
  (G3080c2b, for the complex square root).

    posCR a            the Cauchy real (max(a_n, 0))_n; posCR_nn, posCR_ge (posCR a − a ≥ 0)
    posCR_sq           a² − posCR(a)² ≥ 0
    nonneg_of_zero     x ≈ 0 ⇒ x ≥ 0
    abs_ge             c ≥ 0, c · c ≈ a · a ⇒ c − a ≥ 0

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqMonoCR

namespace LibPosCR
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibRat LibSqrtSeq LibIVTRoot LibCRealOrd LibCRSqrt LibSqUniq LibSqMonoCR

/-- max(a, 0) as a Cauchy real. -/
def posCR (a : CR ratR ratPos) : CR ratR ratPos :=
  ⟨fun n => posQ (a.1 n), fun e he =>
    let ⟨N, hN⟩ := a.2 e he
    ⟨N, fun m n hm hn => posQ_lip _ _ _ he.1 (hN m n hm hn)⟩⟩

theorem nn_nonneg {x : CR ratR ratPos} (h : ∀ n, ratPos.nn (x.1 n)) : NonNeg ratR ratPos x := fun e he =>
  ⟨0, fun n _ => by
    unfold le
    rw [show sub ratR (x.1 n) (ratR.neg e) = ratR.add (x.1 n) e by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ (h n) he.1⟩

theorem posCR_nn (a : CR ratR ratPos) : NonNeg ratR ratPos (posCR a) := nn_nonneg fun n => posQ_nn (a.1 n)

theorem posCR_ge (a : CR ratR ratPos) : NonNeg ratR ratPos (realQ.add (posCR a) (realQ.neg a)) :=
  nn_nonneg fun n => by
    have := posQ_ge (a.1 n)
    unfold le at this
    show ratPos.nn (ratR.add (posQ (a.1 n)) (ratR.neg (a.1 n)))
    exact this

/-- y² − max(y,0)² ≥ 0 (pointwise). -/
theorem sq_posQ (y : Q) : ratPos.nn (sub ratR (ratR.mul y y) (ratR.mul (posQ y) (posQ y))) := by
  unfold posQ
  cases hs : sgnQ y with
  | true => show ratPos.nn (sub ratR (ratR.mul y y) (ratR.mul y y)); rw [i0]; exact ratPos.nn_zero
  | false => show ratPos.nn (sub ratR (ratR.mul y y) (ratR.mul ratR.zero ratR.zero)); rw [i1]; exact ratPos.nn_sq y

theorem posCR_sq (a : CR ratR ratPos) :
    NonNeg ratR ratPos (realQ.add (realQ.mul a a) (realQ.neg (realQ.mul (posCR a) (posCR a)))) :=
  nn_nonneg fun n => sq_posQ (a.1 n)

theorem nonneg_zero : NonNeg ratR ratPos realQ.zero := nn_nonneg fun _ => ratPos.nn_zero

/-- x ≈ 0 ⇒ x ≥ 0. -/
theorem nonneg_of_zero {x : CR ratR ratPos} (h : realQ.eqv x realQ.zero) : NonNeg ratR ratPos x :=
  nonneg_congr ratR ratPos ratOF LibRat.one_ne_zero nonneg_zero (realQ.symm h)

/-- Regrouping (A − B) + (B − C) ≈ A − C. -/
theorem regroup (A B C : CR ratR ratPos) :
    realQ.eqv (realQ.add (realQ.add A (realQ.neg B)) (realQ.add B (realQ.neg C))) (realQ.add A (realQ.neg C)) :=
  eqv_of_pt ratR ratPos fun n => by
    show ratR.add (ratR.add (A.1 n) (ratR.neg (B.1 n))) (ratR.add (B.1 n) (ratR.neg (C.1 n))) =
      ratR.add (A.1 n) (ratR.neg (C.1 n))
    lib_ring

/-- **c ≥ 0, c · c ≥ a · a ⇒ c ≥ a.** -/
theorem abs_ge' (a c : CR ratR ratPos) (hc : NonNeg ratR ratPos c)
    (h1 : NonNeg ratR ratPos (realQ.add (realQ.mul c c) (realQ.neg (realQ.mul a a)))) :
    NonNeg ratR ratPos (realQ.add c (realQ.neg a)) := by
  have h2 := nonneg_congr ratR ratPos ratOF LibRat.one_ne_zero
    (nonneg_add ratR ratPos ratOF LibRat.one_ne_zero h1 (posCR_sq a)) (regroup _ _ _)
  have h3 := sq_mono_cr c (posCR a) hc (posCR_nn a) h2
  exact nonneg_congr ratR ratPos ratOF LibRat.one_ne_zero
    (nonneg_add ratR ratPos ratOF LibRat.one_ne_zero h3 (posCR_ge a)) (regroup _ _ _)

/-- **c ≥ 0, c · c ≈ a · a ⇒ c ≥ a.** -/
theorem abs_ge (a c : CR ratR ratPos) (hc : NonNeg ratR ratPos c) (h : realQ.eqv (realQ.mul c c) (realQ.mul a a)) :
    NonNeg ratR ratPos (realQ.add c (realQ.neg a)) := by
  apply abs_ge' a c hc
  apply nonneg_of_zero
  have := realQ.add_congr h (realQ.refl (realQ.neg (realQ.mul a a)))
  exact realQ.trans this (realQ.add_neg _)

end LibPosCR

#print axioms LibPosCR.nn_nonneg
#print axioms LibPosCR.posCR_nn
#print axioms LibPosCR.posCR_ge
#print axioms LibPosCR.sq_posQ
#print axioms LibPosCR.posCR_sq
#print axioms LibPosCR.nonneg_zero
#print axioms LibPosCR.nonneg_of_zero
#print axioms LibPosCR.regroup
#print axioms LibPosCR.abs_ge'
#print axioms LibPosCR.abs_ge
