/-
  lib/CxRatSqrt.lean — T46 shared library: rational approximate square roots of rational complex numbers
  p + q i with explicit error terms (G3080c4(i), part 1: definitions and the real part).

    sS p q, rr, xP, yM, uu, vv, ww     S = p² + q², r = lo_n(√S), x = (r + p)/2, y = (r − p)/2,
                                       u = lo_n(√max(x,0)), v = lo_n(√max(y,0)), w = (u, ±v) (sign of q)
    lo_facts                           lo ≥ 0, lo² ≤ a, a − lo² ≤ gap a n
    xy_diff                            x − y = p
    neg_part                           r ≥ 0, r + p ≤ 0 ⇒ ((r + p)/2)² ≤ (S − r²)/4
    posQ_err                           0 ≤ max(x,0) − x and (max(x,0) − x)² ≤ c when x ≤ 0 ⇒ x² ≤ c
    re_up, re_dn                       (u² − v²) − p ≤ gap M n + d₁,  p − (u² − v²) ≤ gap P n + d₂

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqrtData

namespace LibCxRatSqrt
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibSqrtSeq LibSqrtLip LibIVTRoot LibCxSqrtQ

def sS (p q : Q) : Q := ratR.add (ratR.mul p p) (ratR.mul q q)
def rr (p q : Q) (n : Nat) : Q := sqLo (sS p q) n
def xP (p q : Q) (n : Nat) : Q := ratR.mul (ratR.add (rr p q n) p) H
def yM (p q : Q) (n : Nat) : Q := ratR.mul (ratR.add (rr p q n) (ratR.neg p)) H
def uu (p q : Q) (n : Nat) : Q := sqLo (posQ (xP p q n)) n
def vv (p q : Q) (n : Nat) : Q := sqLo (posQ (yM p q n)) n
def ww (p q : Q) (n : Nat) : Q × Q := (uu p q n, cond (sgnQ q) (vv p q n) (ratR.neg (vv p q n)))

theorem sS_nn (p q : Q) : ratPos.nn (sS p q) := ratPos.nn_add _ _ (ratPos.nn_sq p) (ratPos.nn_sq q)

/-- Facts on a bisection lower end: 0 ≤ lo, lo² ≤ a, a − lo² ≤ gap a n. -/
theorem lo_facts (a : Q) (ha : ratPos.nn a) (n : Nat) :
    ratPos.nn (sqLo a n) ∧ le ratR ratPos (ratR.mul (sqLo a n) (sqLo a n)) a ∧
      le ratR ratPos (sub ratR a (ratR.mul (sqLo a n) (sqLo a n))) (gap a n) := by
  obtain ⟨i1, _, _, i4, i5, _⟩ := sq_bracket a ha n
  refine ⟨?_, i4, ?_⟩
  · have := i1; unfold le at this
    rw [show sub ratR (sqLo a n) ratR.zero = sqLo a n by unfold sub; lib_ring] at this; exact this
  · unfold le gap
    rw [show sub ratR (sub ratR (ratR.mul (sqHi a n) (sqHi a n)) (ratR.mul (sqLo a n) (sqLo a n)))
        (sub ratR a (ratR.mul (sqLo a n) (sqLo a n))) = sub ratR (ratR.mul (sqHi a n) (sqHi a n)) a by
      unfold sub; lib_ring]
    exact i5

section Gen
variable {R : Type} (K : CRing R)

theorem g_xy (r p h : R) (hh : K.add h h = K.one) :
    sub K (K.mul (K.add r p) h) (K.mul (K.add r (K.neg p)) h) = p := by
  have : sub K (K.mul (K.add r p) h) (K.mul (K.add r (K.neg p)) h) = K.mul p (K.add h h) := by unfold sub; lib_ring
  rw [this, hh]; lib_ring

theorem g_np (r p h : R) (hh : K.add h h = K.one) :
    K.neg (K.add r p) = K.add (K.neg (K.mul (K.add r p) h)) (K.neg (K.mul (K.add r p) h)) := by
  have : K.add (K.neg (K.mul (K.add r p) h)) (K.neg (K.mul (K.add r p) h)) = K.mul (K.neg (K.add r p)) (K.add h h) := by
    lib_ring
  rw [this, hh]; lib_ring

theorem g_neg (r p q h : R) :
    sub K (K.mul (sub K (K.add (K.mul p p) (K.mul q q)) (K.mul r r)) (K.mul h h))
          (K.mul (K.mul (K.add r p) h) (K.mul (K.add r p) h)) =
      K.mul (K.mul h h) (K.add (K.mul q q) (K.mul (K.add r r) (K.neg (K.add r p)))) := by
  unfold sub; lib_ring

theorem g_re_up (u v P M x y g d : R) :
    sub K (K.add g d) (sub K (sub K (K.mul u u) (K.mul v v)) (sub K x y)) =
      K.add (sub K g (sub K M (K.mul v v))) (K.add (sub K d (sub K P x)) (K.add (sub K P (K.mul u u)) (sub K M y))) := by
  unfold sub; lib_ring

theorem g_re_dn (u v P M x y g d : R) :
    sub K (K.add g d) (sub K (sub K x y) (sub K (K.mul u u) (K.mul v v))) =
      K.add (sub K g (sub K P (K.mul u u))) (K.add (sub K d (sub K M y)) (K.add (sub K M (K.mul v v)) (sub K P x))) := by
  unfold sub; lib_ring

end Gen

theorem xy_diff (p q : Q) (n : Nat) : sub ratR (xP p q n) (yM p q n) = p := g_xy ratR _ _ _ hh1

/-- r ≥ 0, x = (r + p)/2 ≤ 0 ⇒ x² ≤ (S − r²)/4. -/
theorem neg_part (r p q : Q) (hr : ratPos.nn r) (hx : ratPos.nn (ratR.neg (ratR.mul (ratR.add r p) H))) :
    le ratR ratPos (ratR.mul (ratR.mul (ratR.add r p) H) (ratR.mul (ratR.add r p) H))
      (ratR.mul (sub ratR (sS p q) (ratR.mul r r)) (ratR.mul H H)) := by
  have hn : ratPos.nn (ratR.neg (ratR.add r p)) := by rw [g_np ratR r p H hh1]; exact ratPos.nn_add _ _ hx hx
  unfold le sS; rw [g_neg]
  exact ratPos.nn_mul _ _ (ratPos.nn_sq H) (ratPos.nn_add _ _ (ratPos.nn_sq q) (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hr hr) hn))

/-- Error of the positive part. -/
theorem posQ_err (x c : Q) (hc : ratPos.nn c) (h : ratPos.nn (ratR.neg x) → le ratR ratPos (ratR.mul x x) c) :
    ratPos.nn (sub ratR (posQ x) x) ∧
      le ratR ratPos (ratR.mul (sub ratR (posQ x) x) (sub ratR (posQ x) x)) c := by
  unfold posQ
  cases hs : sgnQ x with
  | true =>
    show ratPos.nn (sub ratR x x) ∧ le ratR ratPos (ratR.mul (sub ratR x x) (sub ratR x x)) c
    rw [show sub ratR x x = ratR.zero by unfold sub; lib_ring]
    refine ⟨ratPos.nn_zero, ?_⟩
    unfold le; rw [show sub ratR c (ratR.mul ratR.zero ratR.zero) = c by unfold sub; lib_ring]; exact hc
  | false =>
    show ratPos.nn (sub ratR ratR.zero x) ∧ le ratR ratPos (ratR.mul (sub ratR ratR.zero x) (sub ratR ratR.zero x)) c
    rw [show sub ratR ratR.zero x = ratR.neg x by unfold sub; lib_ring,
      show ratR.mul (ratR.neg x) (ratR.neg x) = ratR.mul x x by lib_ring]
    exact ⟨sgnQ_f x hs, h (sgnQ_f x hs)⟩

/-- **Real part, upper side.** -/
theorem re_up (u v P M x y p g d : Q) (hxy : sub ratR x y = p)
    (a1 : le ratR ratPos (ratR.mul u u) P) (a2 : le ratR ratPos (sub ratR M (ratR.mul v v)) g)
    (a3 : le ratR ratPos (sub ratR P x) d) (a4 : ratPos.nn (sub ratR M y)) :
    le ratR ratPos (sub ratR (sub ratR (ratR.mul u u) (ratR.mul v v)) p) (ratR.add g d) := by
  unfold le; rw [← hxy, g_re_up]
  exact ratPos.nn_add _ _ a2 (ratPos.nn_add _ _ a3 (ratPos.nn_add _ _ a1 a4))

/-- **Real part, lower side.** -/
theorem re_dn (u v P M x y p g d : Q) (hxy : sub ratR x y = p)
    (b1 : le ratR ratPos (sub ratR P (ratR.mul u u)) g) (b2 : le ratR ratPos (ratR.mul v v) M)
    (b3 : le ratR ratPos (sub ratR M y) d) (b4 : ratPos.nn (sub ratR P x)) :
    le ratR ratPos (sub ratR p (sub ratR (ratR.mul u u) (ratR.mul v v))) (ratR.add g d) := by
  unfold le; rw [← hxy, g_re_dn]
  exact ratPos.nn_add _ _ b1 (ratPos.nn_add _ _ b3 (ratPos.nn_add _ _ b2 b4))

end LibCxRatSqrt

#print axioms LibCxRatSqrt.sS_nn
#print axioms LibCxRatSqrt.lo_facts
#print axioms LibCxRatSqrt.g_xy
#print axioms LibCxRatSqrt.g_np
#print axioms LibCxRatSqrt.g_neg
#print axioms LibCxRatSqrt.g_re_up
#print axioms LibCxRatSqrt.g_re_dn
#print axioms LibCxRatSqrt.xy_diff
#print axioms LibCxRatSqrt.neg_part
#print axioms LibCxRatSqrt.posQ_err
#print axioms LibCxRatSqrt.re_up
#print axioms LibCxRatSqrt.re_dn
