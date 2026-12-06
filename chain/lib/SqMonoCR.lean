/-
  lib/SqMonoCR.lean — T46 shared library: comparing nonnegative Cauchy reals through their squares
  (G3080c2a, for the complex square root: r = √(a² + b²) ≥ |a|).

    mono_side     one index: −t ≤ y, c;  c² − y² ≤ t² ·2  ⇒  c − y ≤ 4t
    sq_mono_cr    y, c ≥ 0, y · y − c · c ≥ 0 ⇒ y − c ≥ 0   (NonNeg)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqUniq

namespace LibSqMonoCR
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibRat LibSqrtSeq LibSqrtLip LibIVTRoot LibCRealOrd LibCRSqrt LibSqUniq

/-- One index: c − y ≤ 4t. -/
theorem mono_side (y c t : Q) (ht : ratPos.nn t)
    (hy : le ratR ratPos (ratR.neg t) y) (hc : le ratR ratPos (ratR.neg t) c)
    (h : le ratR ratPos (sub ratR (ratR.mul c c) (ratR.mul y y)) (ratR.mul t t)) :
    le ratR ratPos (sub ratR c y) (ratR.add (ratR.add t t) (ratR.add t t)) := by
  obtain ⟨by0, by1⟩ := posQ_sq y t ht hy
  obtain ⟨bc0, bc1⟩ := posQ_sq c t ht hc
  have hh2 : ratPos.nn (ratR.add t t) := ratPos.nn_add _ _ ht ht
  have dn : le ratR ratPos (sub ratR (ratR.mul (posQ c) (posQ c)) (ratR.mul (posQ y) (posQ y)))
      (ratR.mul (ratR.add t t) (ratR.add t t)) := by
    unfold le; rw [i5 ratR c y, i7]
    exact ratPos.nn_add _ _ h (ratPos.nn_add _ _ bc0 (ratPos.nn_add _ _ by1
      (ratPos.nn_add _ _ (ratPos.nn_sq t) (ratPos.nn_sq t))))
  have s := rat_sq_side (posQ c) (posQ y) (ratR.add t t) (posQ_nn y) hh2 dn
  have vc : le ratR ratPos (sub ratR (posQ y) y) (ratR.add t t) :=
    le_trans ratR ratPos (posQ_close y t ht hy) (by unfold le; rw [i9]; exact ht)
  unfold le; rw [i8 ratR (posQ c) c (posQ y) y]
  exact ratPos.nn_add _ _ (posQ_ge c) (ratPos.nn_add _ _ s vc)

/-- **y, c ≥ 0 and y² ≥ c² ⇒ y ≥ c.** -/
theorem sq_mono_cr (y c : CR ratR ratPos) (hy : NonNeg ratR ratPos y) (hc : NonNeg ratR ratPos c)
    (h : NonNeg ratR ratPos (realQ.add (realQ.mul y y) (realQ.neg (realQ.mul c c)))) :
    NonNeg ratR ratPos (realQ.add y (realQ.neg c)) := by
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
  have h3 : le ratR ratPos (sub ratR (ratR.mul (c.1 n) (c.1 n)) (ratR.mul (y.1 n) (y.1 n))) (ratR.mul t t) := by
    have := hN3 n n3
    unfold le at this ⊢
    rw [show sub ratR (ratR.mul t t) (sub ratR (ratR.mul (c.1 n) (c.1 n)) (ratR.mul (y.1 n) (y.1 n))) =
      sub ratR (ratR.add (ratR.mul (y.1 n) (y.1 n)) (ratR.neg (ratR.mul (c.1 n) (c.1 n)))) (ratR.neg (ratR.mul t t)) by
        unfold sub; lib_ring]
    exact this
  have m := mono_side (y.1 n) (c.1 n) t hq.1 (hN1 n n1) (hN2 n n2) h3
  rw [← ee]
  show ratPos.nn (sub ratR (ratR.add (y.1 n) (ratR.neg (c.1 n))) (ratR.neg (ratR.add (ratR.add t t) (ratR.add t t))))
  rw [show sub ratR (ratR.add (y.1 n) (ratR.neg (c.1 n))) (ratR.neg (ratR.add (ratR.add t t) (ratR.add t t))) =
    sub ratR (ratR.add (ratR.add t t) (ratR.add t t)) (sub ratR (c.1 n) (y.1 n)) by unfold sub; lib_ring]
  exact m

end LibSqMonoCR

#print axioms LibSqMonoCR.mono_side
#print axioms LibSqMonoCR.sq_mono_cr
