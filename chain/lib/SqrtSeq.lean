/-
  lib/SqrtSeq.lean — T46 shared library: the bisection for √a over ℚ as data (step 1 of a native
  square root of any nonnegative Cauchy real, G3080b).

    sqLo a n, sqHi a n        endpoints after n bisection steps of x² − a on [0, 1 + a]
    sq_bracket                0 ≤ lo ≤ hi ≤ 1 + a,  lo² ≤ a ≤ hi²,  hi − lo = (1 + a)/2^n
    posQ x                    max(x, 0) by the sign test; posQ_nn, posQ_ge, posQ_of_nn

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RatSqrt

namespace LibSqrtSeq
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibRat LibRatSqrt LibIVTRoot

/-- 1 + a. -/
def top (a : Q) : Q := ratR.add ratR.one a

/-- Bisection state for √a after n steps. -/
def sqSt (a : Q) (n : Nat) : Q × Q :=
  st ratR ratPos ratOF sgnQ (sqP ratR a) ratR.zero (top a) n

def sqLo (a : Q) (n : Nat) : Q := (sqSt a n).1
def sqHi (a : Q) (n : Nat) : Q := (sqSt a n).2

section Gen
variable {R : Type} (K : CRing R)

theorem nn_ev_lo (a x : R) : K.neg (LibPoly.ev K (sqP K a) x) = sub K a (K.mul x x) := by
  rw [sq_ev]; unfold sub; lib_ring

theorem nn_ev_hi (a x : R) : LibPoly.ev K (sqP K a) x = sub K (K.mul x x) a := by
  rw [sq_ev]; unfold sub; lib_ring

end Gen

/-- **Bracket.** -/
theorem sq_bracket (a : Q) (ha : ratPos.nn a) (n : Nat) :
    le ratR ratPos ratR.zero (sqLo a n) ∧ le ratR ratPos (sqLo a n) (sqHi a n) ∧ le ratR ratPos (sqHi a n) (top a) ∧
    le ratR ratPos (ratR.mul (sqLo a n) (sqLo a n)) a ∧ le ratR ratPos a (ratR.mul (sqHi a n) (sqHi a n)) ∧
    sub ratR (sqHi a n) (sqLo a n) = ratR.mul (top a) (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n) := by
  have h1 : ratPos.nn (top a) := ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) ha
  have hab : ratPos.nn (sub ratR (top a) ratR.zero) := by unfold top; rw [sub_one_a]; exact h1
  have hfa : ratPos.nn (ratR.neg (LibPoly.ev ratR (sqP ratR a) ratR.zero)) := by rw [sq_at0]; exact ha
  have hfb : ratPos.nn (LibPoly.ev ratR (sqP ratR a) (top a)) := by
    unfold top; rw [sq_at1]; exact ratPos.nn_add _ _ h1 (ratPos.nn_sq a)
  obtain ⟨i1, i2, i3⟩ := LibIVTBound.st_in ratR ratPos ratOF LibRat.one_ne_zero sgnQ (sqP ratR a)
    ratR.zero (top a) hab n
  obtain ⟨j1, j2, j3⟩ := st_inv ratR ratPos ratOF LibRat.one_ne_zero sgnQ sgnQ_t sgnQ_f (sqP ratR a)
    ratR.zero (top a) hfa hfb n
  refine ⟨i1, i2, i3, ?_, ?_, ?_⟩
  · show ratPos.nn (sub ratR a _); rw [← nn_ev_lo]; exact j1
  · show ratPos.nn (sub ratR _ a); rw [← nn_ev_hi]; exact j2
  · show sub ratR (sqSt a n).2 (sqSt a n).1 = _
    unfold sqSt
    rw [j3, show sub ratR (top a) ratR.zero = top a by unfold top; exact sub_one_a ratR a]

/-! ## Positive part -/

/-- max(x, 0). -/
def posQ (x : Q) : Q := cond (sgnQ x) x ratR.zero

theorem posQ_nn (x : Q) : ratPos.nn (posQ x) := by
  unfold posQ
  cases h : sgnQ x with
  | true => exact sgnQ_t x h
  | false => exact ratPos.nn_zero

theorem posQ_ge (x : Q) : le ratR ratPos x (posQ x) := by
  unfold posQ
  cases h : sgnQ x with
  | true => exact le_refl ratR ratPos x
  | false =>
    show ratPos.nn (sub ratR ratR.zero x)
    rw [show sub ratR ratR.zero x = ratR.neg x by unfold sub; lib_ring]; exact sgnQ_f x h

theorem posQ_of_nn (x : Q) (hx : ratPos.nn x) : posQ x = x := by
  unfold posQ
  cases h : sgnQ x with
  | true => rfl
  | false =>
    show ratR.zero = x
    exact (ratOF.antisymm x hx (sgnQ_f x h)).symm

/-- If x ≥ −e then 0 ≤ max(x, 0) − x ≤ e. -/
theorem posQ_close (x e : Q) (he : ratPos.nn e) (h : le ratR ratPos (ratR.neg e) x) :
    le ratR ratPos (sub ratR (posQ x) x) e := by
  unfold posQ
  cases hs : sgnQ x with
  | true =>
    show ratPos.nn (sub ratR e (sub ratR x x))
    rw [show sub ratR e (sub ratR x x) = e by unfold sub; lib_ring]; exact he
  | false =>
    show ratPos.nn (sub ratR e (sub ratR ratR.zero x))
    have : sub ratR e (sub ratR ratR.zero x) = sub ratR x (ratR.neg e) := by unfold sub; lib_ring
    rw [this]; exact h

end LibSqrtSeq

#print axioms LibSqrtSeq.nn_ev_lo
#print axioms LibSqrtSeq.nn_ev_hi
#print axioms LibSqrtSeq.sq_bracket
#print axioms LibSqrtSeq.posQ_nn
#print axioms LibSqrtSeq.posQ_ge
#print axioms LibSqrtSeq.posQ_of_nn
#print axioms LibSqrtSeq.posQ_close
