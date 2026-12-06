/-
  lib/SqrtLip.lean — T46 shared library: closeness of bisection square roots (step 2 of a native
  square root of any nonnegative Cauchy real, G3080b).

    decQ                       decidable equality of reduced fractions (numerator and denominator)
    sq_gap                     0 ≤ v ≤ u ⇒ (u − v)² ≤ u² − v²
    gap a n                    hi² − lo² of the n-th bisection step for √a
    lo_close                   (a − b) + gap b n ≤ E² and (b − a) + gap a m ≤ E² ⇒ |lo_a(m) − lo_b(n)| ≤ E
    gap_le                     gap a n ≤ 2 (1 + a) · (1 + a)/2^n

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqrtSeq
import lib.SqLe

namespace LibSqrtLip
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibSqrtSeq

/-- Decidable equality of the chain's rationals. -/
instance decQ : DecidableEq Q := fun x y =>
  if h : x.num = y.num ∧ x.den = y.den then
    isTrue (by
      obtain ⟨n1, d1, p1, r1⟩ := x
      obtain ⟨n2, d2, p2, r2⟩ := y
      obtain ⟨h1, h2⟩ := h
      cases h1; cases h2; rfl)
  else isFalse (fun e => h ⟨congrArg Q.num e, congrArg Q.den e⟩)

section Gen
variable {R : Type} (K : CRing R) (P : Pos K)

theorem gap_id (u v : R) :
    sub K (sub K (K.mul u u) (K.mul v v)) (K.mul (sub K u v) (sub K u v)) = K.mul (K.add v v) (sub K u v) := by
  unfold sub; lib_ring

/-- 0 ≤ v ≤ u ⇒ (u − v)² ≤ u² − v². -/
theorem sq_gap {u v : R} (hv : P.nn v) (h : le K P v u) :
    le K P (K.mul (sub K u v) (sub K u v)) (sub K (K.mul u u) (K.mul v v)) := by
  unfold le; rw [gap_id]; exact P.nn_mul _ _ (P.nn_add _ _ hv hv) h

theorem split_id (a b u v hb : R) :
    sub K (K.add (sub K a b) (sub K (K.mul hb hb) (K.mul v v))) (sub K (K.mul u u) (K.mul v v)) =
    K.add (sub K a (K.mul u u)) (sub K (K.mul hb hb) b) := by
  unfold sub; lib_ring

theorem neg_sub' (u v : R) : K.neg (sub K u v) = sub K v u := by unfold sub; lib_ring

theorem sub_zero2 (q x : R) (hx : P.nn (K.neg x)) (hq : P.nn q) : P.nn (sub K q x) := by
  rw [show sub K q x = K.add q (K.neg x) by unfold sub; lib_ring]; exact P.nn_add _ _ hq hx

end Gen

/-- hi² − lo² of the n-th step. -/
def gap (a : Q) (n : Nat) : Q :=
  sub ratR (ratR.mul (sqHi a n) (sqHi a n)) (ratR.mul (sqLo a n) (sqLo a n))

/-- One side: lo_a(m) − lo_b(n) ≤ E. -/
theorem lo_side (a b : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) (m n : Nat) (E : Q) (hE : ratPos.nn E)
    (h : le ratR ratPos (ratR.add (sub ratR a b) (gap b n)) (ratR.mul E E)) :
    le ratR ratPos (sub ratR (sqLo a m) (sqLo b n)) E := by
  obtain ⟨_, _, _, ua, _, _⟩ := sq_bracket a ha m
  obtain ⟨v0, _, _, _, vb, _⟩ := sq_bracket b hb n
  cases ratOF.total (sub ratR (sqLo a m) (sqLo b n)) with
  | inr hneg => exact sub_zero2 ratR ratPos E _ hneg hE
  | inl hpos =>
    have hv : ratPos.nn (sqLo b n) := by
      have := v0; unfold le at this; rw [show sub ratR (sqLo b n) ratR.zero = sqLo b n by unfold sub; lib_ring] at this
      exact this
    have hvu : le ratR ratPos (sqLo b n) (sqLo a m) := hpos
    have s1 := sq_gap ratR ratPos hv hvu
    have s2 : le ratR ratPos (sub ratR (ratR.mul (sqLo a m) (sqLo a m)) (ratR.mul (sqLo b n) (sqLo b n)))
        (ratR.add (sub ratR a b) (gap b n)) := by
      unfold le gap; rw [split_id]; exact ratPos.nn_add _ _ ua vb
    exact LibSqLe.le_of_sq_le ratR ratPos ratOF hE (le_trans ratR ratPos s1 (le_trans ratR ratPos s2 h))

/-- **Closeness of bisection square roots.** -/
theorem lo_close (a b : Q) (ha : ratPos.nn a) (hb : ratPos.nn b) (m n : Nat) (E : Q) (hE : ratPos.nn E)
    (h1 : le ratR ratPos (ratR.add (sub ratR a b) (gap b n)) (ratR.mul E E))
    (h2 : le ratR ratPos (ratR.add (sub ratR b a) (gap a m)) (ratR.mul E E)) :
    Close ratR ratPos E (sqLo a m) (sqLo b n) :=
  ⟨lo_side a b ha hb m n E hE h1, lo_side b a hb ha n m E hE h2⟩

section Gen2
variable {R : Type} (K : CRing R) (P : Pos K)

theorem gap_fac (h l : R) :
    sub K (K.mul h h) (K.mul l l) = K.mul (sub K h l) (K.add h l) := by unfold sub; lib_ring

theorem gap_bound_id (d t h l : R) :
    sub K (K.mul (K.add t t) d) (K.mul d (K.add h l)) = K.mul d (K.add (sub K t h) (sub K t l)) := by
  unfold sub; lib_ring

end Gen2

/-- **gap a n ≤ 2 (1 + a) · (1 + a)/2^n.** -/
theorem gap_le (a : Q) (ha : ratPos.nn a) (n : Nat) :
    le ratR ratPos (gap a n)
      (ratR.mul (ratR.add (top a) (top a)) (ratR.mul (top a) (LibGeomCauchy.pw ratR (LibIVTRoot.hv ratR ratPos ratOF) n))) := by
  obtain ⟨_, i2, i3, _, _, id⟩ := sq_bracket a ha n
  unfold gap le
  rw [gap_fac, id, gap_bound_id]
  have hd : ratPos.nn (ratR.mul (top a) (LibGeomCauchy.pw ratR (LibIVTRoot.hv ratR ratPos ratOF) n)) := by
    rw [← id]; exact i2
  exact ratPos.nn_mul _ _ hd (ratPos.nn_add _ _ i3 (le_trans ratR ratPos i2 i3))

end LibSqrtLip

#print axioms LibSqrtLip.decQ
#print axioms LibSqrtLip.gap_id
#print axioms LibSqrtLip.sq_gap
#print axioms LibSqrtLip.split_id
#print axioms LibSqrtLip.neg_sub'
#print axioms LibSqrtLip.sub_zero2
#print axioms LibSqrtLip.lo_side
#print axioms LibSqrtLip.lo_close
#print axioms LibSqrtLip.gap_fac
#print axioms LibSqrtLip.gap_bound_id
#print axioms LibSqrtLip.gap_le
