/-
  lib/SqUniq.lean — T46 shared library: uniqueness of nonnegative square roots of Cauchy reals
  (G3080c1, toward a native square root of chain complex numbers).

    posQ_sq        −δ ≤ y ⇒ 0 ≤ y² − max(y,0)² ≤ δ²
    rat_sq_close   u, v ≥ 0, |u² − v²| ≤ E² ⇒ |u − v| ≤ E
    sq_uniq        y, c ≥ 0 (NonNeg), y · y ≈ c · c ⇒ y ≈ c

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRSqrt
import lib.SqMono

namespace LibSqUniq
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibRat LibSqrtSeq LibSqrtLip LibIVTRoot LibCRealOrd LibCRSqrt

section Gen
variable {R : Type} (K : CRing R) (P : Pos K)

theorem i0 (y : R) : sub K (K.mul y y) (K.mul y y) = K.zero := by unfold sub; lib_ring
theorem i1 (y : R) : sub K (K.mul y y) (K.mul K.zero K.zero) = K.mul y y := by unfold sub; lib_ring
theorem i2 (y : R) : K.mul y y = K.mul (K.neg y) (K.neg y) := by lib_ring
theorem i3 (y d : R) : sub K d (K.neg y) = sub K y (K.neg d) := by unfold sub; lib_ring
theorem i4 (x : R) : sub K x K.zero = x := by unfold sub; lib_ring

/-- Splitting u² − v² through y, c. -/
theorem i5 (y c u v : R) :
    sub K (K.mul u u) (K.mul v v) =
      K.add (K.add (sub K (K.mul y y) (K.mul c c)) (K.neg (sub K (K.mul y y) (K.mul u u)))) (sub K (K.mul c c) (K.mul v v)) := by
  unfold sub; lib_ring

theorem i7 (A B C t : R) :
    sub K (K.mul (K.add t t) (K.add t t)) (K.add (K.add A (K.neg B)) C) =
      K.add (sub K (K.mul t t) A) (K.add B (K.add (sub K (K.mul t t) C) (K.add (K.mul t t) (K.mul t t)))) := by
  unfold sub; lib_ring

theorem i8 (u y v c h : R) :
    sub K (K.add h h) (sub K y c) = K.add (sub K u y) (K.add (sub K h (sub K u v)) (sub K h (sub K v c))) := by
  unfold sub; lib_ring

theorem i9 (t : R) : sub K (K.add t t) t = t := by unfold sub; lib_ring

end Gen

/-- −δ ≤ y ⇒ 0 ≤ y² − max(y,0)² ≤ δ². -/
theorem posQ_sq (y δ : Q) (_hδ : ratPos.nn δ) (h : le ratR ratPos (ratR.neg δ) y) :
    ratPos.nn (sub ratR (ratR.mul y y) (ratR.mul (posQ y) (posQ y))) ∧
    le ratR ratPos (sub ratR (ratR.mul y y) (ratR.mul (posQ y) (posQ y))) (ratR.mul δ δ) := by
  unfold posQ
  cases hs : sgnQ y with
  | true =>
    show ratPos.nn (sub ratR (ratR.mul y y) (ratR.mul y y)) ∧ le ratR ratPos (sub ratR (ratR.mul y y) (ratR.mul y y)) _
    rw [i0]
    refine ⟨ratPos.nn_zero, ?_⟩
    unfold le; rw [i4]; exact ratPos.nn_sq δ
  | false =>
    show ratPos.nn (sub ratR (ratR.mul y y) (ratR.mul ratR.zero ratR.zero)) ∧
      le ratR ratPos (sub ratR (ratR.mul y y) (ratR.mul ratR.zero ratR.zero)) _
    rw [i1]
    refine ⟨ratPos.nn_sq y, ?_⟩
    have hy : le ratR ratPos (ratR.neg y) δ := by unfold le; rw [i3]; exact h
    rw [i2]
    exact LibSqMono.sq_le_sq ratR ratPos (sgnQ_f y hs) hy

/-- u, v ≥ 0, |u² − v²| ≤ E² ⇒ |u − v| ≤ E (one side). -/
theorem rat_sq_side (u v E : Q) (hv : ratPos.nn v) (hE : ratPos.nn E)
    (h : le ratR ratPos (sub ratR (ratR.mul u u) (ratR.mul v v)) (ratR.mul E E)) :
    le ratR ratPos (sub ratR u v) E := by
  cases ratOF.total (sub ratR u v) with
  | inr hneg => exact sub_zero2 ratR ratPos E _ hneg hE
  | inl hpos =>
    exact LibSqLe.le_of_sq_le ratR ratPos ratOF hE (le_trans ratR ratPos (sq_gap ratR ratPos hv hpos) h)

theorem rat_sq_close (u v E : Q) (hu : ratPos.nn u) (hv : ratPos.nn v) (hE : ratPos.nn E)
    (h1 : le ratR ratPos (sub ratR (ratR.mul u u) (ratR.mul v v)) (ratR.mul E E))
    (h2 : le ratR ratPos (sub ratR (ratR.mul v v) (ratR.mul u u)) (ratR.mul E E)) :
    Close ratR ratPos E u v :=
  ⟨rat_sq_side u v E hv hE h1, rat_sq_side v u E hu hE h2⟩

/-- One side, at one index. -/
theorem uniq_side (y c t : Q) (ht : ratPos.nn t)
    (hy : le ratR ratPos (ratR.neg t) y) (hc : le ratR ratPos (ratR.neg t) c)
    (h1 : le ratR ratPos (sub ratR (ratR.mul y y) (ratR.mul c c)) (ratR.mul t t))
    (h2 : le ratR ratPos (sub ratR (ratR.mul c c) (ratR.mul y y)) (ratR.mul t t)) :
    le ratR ratPos (sub ratR y c) (ratR.add (ratR.add t t) (ratR.add t t)) := by
  have hh2 : ratPos.nn (ratR.add t t) := ratPos.nn_add _ _ ht ht
  obtain ⟨by0, by1⟩ := posQ_sq y t ht hy
  obtain ⟨bc0, bc1⟩ := posQ_sq c t ht hc
  have up : le ratR ratPos (sub ratR (ratR.mul (posQ y) (posQ y)) (ratR.mul (posQ c) (posQ c)))
      (ratR.mul (ratR.add t t) (ratR.add t t)) := by
    unfold le; rw [i5 ratR y c, i7]
    exact ratPos.nn_add _ _ h1 (ratPos.nn_add _ _ by0 (ratPos.nn_add _ _ bc1
      (ratPos.nn_add _ _ (ratPos.nn_sq t) (ratPos.nn_sq t))))
  have dn : le ratR ratPos (sub ratR (ratR.mul (posQ c) (posQ c)) (ratR.mul (posQ y) (posQ y)))
      (ratR.mul (ratR.add t t) (ratR.add t t)) := by
    unfold le; rw [i5 ratR c y, i7]
    exact ratPos.nn_add _ _ h2 (ratPos.nn_add _ _ bc0 (ratPos.nn_add _ _ by1
      (ratPos.nn_add _ _ (ratPos.nn_sq t) (ratPos.nn_sq t))))
  have cl := rat_sq_close (posQ y) (posQ c) (ratR.add t t) (posQ_nn y) (posQ_nn c) hh2 up dn
  have vc : le ratR ratPos (sub ratR (posQ c) c) (ratR.add t t) :=
    le_trans ratR ratPos (posQ_close c t ht hc) (by unfold le; rw [i9]; exact ht)
  unfold le; rw [i8 ratR (posQ y) y (posQ c) c]
  exact ratPos.nn_add _ _ (posQ_ge y) (ratPos.nn_add _ _ cl.1 vc)

/-- **Uniqueness of nonnegative square roots.** -/
theorem sq_uniq (y c : CR ratR ratPos) (hy : NonNeg ratR ratPos y) (hc : NonNeg ratR ratPos c)
    (h : realQ.eqv (realQ.mul y y) (realQ.mul c c)) : realQ.eqv y c := by
  intro e he
  have hh := half_pos ratR ratPos ratOF he
  have hq := half_pos ratR ratPos ratOF hh
  let t := half ratR ratPos ratOF (half ratR ratPos ratOF e)
  have hX : PosE ratR ratPos (ratR.mul t t) :=
    ⟨ratPos.nn_sq t, LibCRealOrd.mul_ne_zero' ratR ratPos ratOF hq.2 hq.2⟩
  obtain ⟨N1, hN1⟩ := hy t hq
  obtain ⟨N2, hN2⟩ := hc t hq
  obtain ⟨N3, hN3⟩ := h _ hX
  have ee : ratR.add (ratR.add t t) (ratR.add t t) = e := by
    show ratR.add (ratR.add t t) (ratR.add t t) = e
    rw [half_add ratR ratPos ratOF hh, half_add ratR ratPos ratOF he]
  refine ⟨N1 + N2 + N3, fun n hn => ?_⟩
  have n1 : N1 ≤ n := le_l (le_l hn)
  have n2 : N2 ≤ n := le_r (le_l hn)
  have n3 : N3 ≤ n := le_r hn
  have cl := hN3 n n3
  rw [← ee]
  exact ⟨uniq_side _ _ t hq.1 (hN1 n n1) (hN2 n n2) cl.1 cl.2,
    uniq_side _ _ t hq.1 (hN2 n n2) (hN1 n n1) cl.2 cl.1⟩

end LibSqUniq

#print axioms LibSqUniq.i0
#print axioms LibSqUniq.i1
#print axioms LibSqUniq.i2
#print axioms LibSqUniq.i3
#print axioms LibSqUniq.i4
#print axioms LibSqUniq.i5
#print axioms LibSqUniq.i7
#print axioms LibSqUniq.i8
#print axioms LibSqUniq.i9
#print axioms LibSqUniq.posQ_sq
#print axioms LibSqUniq.rat_sq_side
#print axioms LibSqUniq.rat_sq_close
#print axioms LibSqUniq.uniq_side
#print axioms LibSqUniq.sq_uniq
