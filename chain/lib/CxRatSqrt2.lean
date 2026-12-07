/-
  lib/CxRatSqrt2.lean — T46 shared library: imaginary part of the rational approximate complex square root
  w_n = ww p q n of lib/CxRatSqrt (G3080c4(i), part 2).
    pos_eq_t, pos_eq_f        posQ x = x (sign test true), = 0 (false)
    four_xy                   0 ≤ q² − 4 X Y ≤ gap S n      (X = max(x,0), Y = max(y,0))
    im_sq_lo, im_sq_up        q² − (2uv)² ≤ T,  (2uv)² ≤ q²   (T = gap S n + 4X·gap Y n + 4Y·gap X n)
    im_close                  T ≤ E² ⇒ |Im(w_n²) − q| ≤ E
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxRatSqrt

namespace LibCxRatSqrt2
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibSqrtSeq LibSqrtLip LibIVTRoot LibCxSqrtQ LibCxRatSqrt LibSqUniq

theorem pos_eq_t (x : Q) (h : sgnQ x = true) : posQ x = x := by unfold posQ; rw [h]; rfl
theorem pos_eq_f (x : Q) (h : sgnQ x = false) : posQ x = ratR.zero := by unfold posQ; rw [h]; rfl

/-- Abbreviations. -/
abbrev X (p q : Q) (n : Nat) : Q := posQ (xP p q n)
abbrev Y (p q : Q) (n : Nat) : Q := posQ (yM p q n)
def T (p q : Q) (n : Nat) : Q :=
  ratR.add (gap (sS p q) n) (ratR.add (ratR.mul (ratR.add (X p q n) (X p q n)) (ratR.add (gap (Y p q n) n) (gap (Y p q n) n)))
    (ratR.mul (ratR.add (Y p q n) (Y p q n)) (ratR.add (gap (X p q n) n) (gap (X p q n) n))))

theorem u_facts (p q : Q) (n : Nat) : ratPos.nn (uu p q n) ∧ le ratR ratPos (ratR.mul (uu p q n) (uu p q n)) (X p q n) ∧
    le ratR ratPos (sub ratR (X p q n) (ratR.mul (uu p q n) (uu p q n))) (gap (X p q n) n) := lo_facts _ (posQ_nn _) n
theorem v_facts (p q : Q) (n : Nat) : ratPos.nn (vv p q n) ∧ le ratR ratPos (ratR.mul (vv p q n) (vv p q n)) (Y p q n) ∧
    le ratR ratPos (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n))) (gap (Y p q n) n) := lo_facts _ (posQ_nn _) n

/-- 0 ≤ q² − 4XY ≤ gap S n. -/
theorem four_xy (p q : Q) (n : Nat) :
    ratPos.nn (sub ratR (ratR.mul q q) (ratR.mul (ratR.add (X p q n) (X p q n)) (ratR.add (Y p q n) (Y p q n)))) ∧
      le ratR ratPos (sub ratR (ratR.mul q q) (ratR.mul (ratR.add (X p q n) (X p q n)) (ratR.add (Y p q n) (Y p q n))))
        (gap (sS p q) n) := by
  obtain ⟨hr, hr2, hg⟩ := lo_facts (sS p q) (sS_nn p q) n
  have hS : ratPos.nn (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))) := hr2
  have hg' : ratPos.nn (sub ratR (gap (sS p q) n) (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n)))) := hg
  -- q² ≤ S − r² ≤ gap when 4XY = 0
  have zero_case : ratPos.nn (sub ratR (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))) (ratR.mul q q)) →
      ratPos.nn (sub ratR (ratR.mul q q) (ratR.mul (ratR.add ratR.zero ratR.zero) (ratR.add (Y p q n) (Y p q n)))) ∧
      le ratR ratPos (sub ratR (ratR.mul q q) (ratR.mul (ratR.add ratR.zero ratR.zero) (ratR.add (Y p q n) (Y p q n)))) (gap (sS p q) n) := by
    intro hq
    rw [show sub ratR (ratR.mul q q) (ratR.mul (ratR.add ratR.zero ratR.zero) (ratR.add (Y p q n) (Y p q n))) = ratR.mul q q by
      unfold sub; lib_ring]
    refine ⟨ratPos.nn_sq q, ?_⟩
    unfold le
    rw [show sub ratR (gap (sS p q) n) (ratR.mul q q) = ratR.add (sub ratR (gap (sS p q) n) (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))))
      (sub ratR (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))) (ratR.mul q q)) by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ hg' hq
  cases hx : sgnQ (xP p q n) with
  | false =>
    have nx := sgnQ_f _ hx
    unfold X; rw [pos_eq_f _ hx]
    apply zero_case
    have nrp : ratPos.nn (ratR.neg (ratR.add (rr p q n) p)) := by
      unfold xP at nx; rw [g_np ratR (rr p q n) p H hh1]; exact ratPos.nn_add _ _ nx nx
    rw [show sub ratR (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))) (ratR.mul q q) =
      ratR.mul (ratR.neg (ratR.add (rr p q n) p)) (ratR.add (ratR.add (rr p q n) (rr p q n)) (ratR.neg (ratR.add (rr p q n) p))) by
      unfold sub sS; lib_ring]
    exact ratPos.nn_mul _ _ nrp (ratPos.nn_add _ _ (ratPos.nn_add _ _ hr hr) nrp)
  | true =>
    cases hy : sgnQ (yM p q n) with
    | false =>
      have ny := sgnQ_f _ hy
      have npr : ratPos.nn (ratR.neg (ratR.add (rr p q n) (ratR.neg p))) := by
        unfold yM at ny; rw [g_np ratR (rr p q n) (ratR.neg p) H hh1]; exact ratPos.nn_add _ _ ny ny
      unfold X Y; rw [pos_eq_f _ hy]
      rw [show sub ratR (ratR.mul q q) (ratR.mul (ratR.add (posQ (xP p q n)) (posQ (xP p q n))) (ratR.add ratR.zero ratR.zero)) =
        sub ratR (ratR.mul q q) (ratR.mul (ratR.add ratR.zero ratR.zero) (ratR.add (Y p q n) (Y p q n))) by unfold sub; lib_ring]
      apply zero_case
      rw [show sub ratR (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))) (ratR.mul q q) =
        ratR.mul (ratR.neg (ratR.add (rr p q n) (ratR.neg p))) (ratR.add (ratR.add (rr p q n) (rr p q n)) (ratR.neg (ratR.add (rr p q n) (ratR.neg p)))) by
        unfold sub sS; lib_ring]
      exact ratPos.nn_mul _ _ npr (ratPos.nn_add _ _ (ratPos.nn_add _ _ hr hr) npr)
    | true =>
      unfold X Y; rw [pos_eq_t _ hx, pos_eq_t _ hy]
      have e : sub ratR (ratR.mul q q) (ratR.mul (ratR.add (xP p q n) (xP p q n)) (ratR.add (yM p q n) (yM p q n))) =
          sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n)) := by
        unfold xP yM sS sub
        lib_lc ratR [hh1] [ratR.neg (ratR.mul (ratR.add (ratR.mul (rr p q n) (rr p q n)) (ratR.neg (ratR.mul p p)))
          (ratR.add (ratR.add H H) ratR.one))]
      rw [e]; exact ⟨hS, hg'⟩

/-- q² − (2uv)² ≤ T and (2uv)² ≤ q². -/
theorem im_sq (p q : Q) (n : Nat) :
    le ratR ratPos (sub ratR (ratR.mul q q) (ratR.mul (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))
      (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)))) (T p q n) ∧
    ratPos.nn (sub ratR (ratR.mul q q) (ratR.mul (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))
      (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)))) := by
  obtain ⟨a0, a1⟩ := four_xy p q n
  obtain ⟨_, u1, u2⟩ := u_facts p q n
  obtain ⟨_, v1, v2⟩ := v_facts p q n
  have hX := posQ_nn (xP p q n)
  unfold le at a1 u1 u2 v1 v2
  have g1 : ratPos.nn (gap (X p q n) n) := by
    have t := ratPos.nn_add _ _ u2 u1
    rw [show ratR.add (sub ratR (gap (X p q n) n) (sub ratR (X p q n) (ratR.mul (uu p q n) (uu p q n))))
      (sub ratR (X p q n) (ratR.mul (uu p q n) (uu p q n))) = gap (X p q n) n by unfold sub; lib_ring] at t
    exact t
  have v2' : ratPos.nn (ratR.mul (vv p q n) (vv p q n)) := ratPos.nn_sq _
  constructor
  · unfold le T
    rw [show sub ratR (ratR.add (gap (sS p q) n) (ratR.add (ratR.mul (ratR.add (X p q n) (X p q n)) (ratR.add (gap (Y p q n) n) (gap (Y p q n) n)))
        (ratR.mul (ratR.add (Y p q n) (Y p q n)) (ratR.add (gap (X p q n) n) (gap (X p q n) n)))))
        (sub ratR (ratR.mul q q) (ratR.mul (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)) (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)))) =
      ratR.add (sub ratR (gap (sS p q) n) (sub ratR (ratR.mul q q) (ratR.mul (ratR.add (X p q n) (X p q n)) (ratR.add (Y p q n) (Y p q n)))))
        (ratR.add (ratR.mul (ratR.add (ratR.add (X p q n) (X p q n)) (ratR.add (X p q n) (X p q n)))
            (sub ratR (gap (Y p q n) n) (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n)))))
          (ratR.add (ratR.mul (ratR.add (ratR.add (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n))) (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n))))
              (ratR.add (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n))) (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n))))) (gap (X p q n) n))
            (ratR.mul (ratR.add (ratR.add (ratR.mul (vv p q n) (vv p q n)) (ratR.mul (vv p q n) (vv p q n)))
              (ratR.add (ratR.mul (vv p q n) (vv p q n)) (ratR.mul (vv p q n) (vv p q n))))
              (sub ratR (gap (X p q n) n) (sub ratR (X p q n) (ratR.mul (uu p q n) (uu p q n))))))) by
      unfold sub; lib_ring]
    have x4 := ratPos.nn_add _ _ (ratPos.nn_add _ _ hX hX) (ratPos.nn_add _ _ hX hX)
    have y4 := ratPos.nn_add _ _ (ratPos.nn_add _ _ v1 v1) (ratPos.nn_add _ _ v1 v1)
    have w4 := ratPos.nn_add _ _ (ratPos.nn_add _ _ v2' v2') (ratPos.nn_add _ _ v2' v2')
    exact ratPos.nn_add _ _ a1 (ratPos.nn_add _ _ (ratPos.nn_mul _ _ x4 v2)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ y4 g1) (ratPos.nn_mul _ _ w4 u2)))
  · rw [show sub ratR (ratR.mul q q) (ratR.mul (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)) (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))) =
      ratR.add (sub ratR (ratR.mul q q) (ratR.mul (ratR.add (X p q n) (X p q n)) (ratR.add (Y p q n) (Y p q n))))
        (ratR.add (ratR.mul (ratR.add (ratR.add (X p q n) (X p q n)) (ratR.add (X p q n) (X p q n))) (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n))))
          (ratR.mul (ratR.add (ratR.add (ratR.mul (vv p q n) (vv p q n)) (ratR.mul (vv p q n) (vv p q n)))
              (ratR.add (ratR.mul (vv p q n) (vv p q n)) (ratR.mul (vv p q n) (vv p q n))))
            (sub ratR (X p q n) (ratR.mul (uu p q n) (uu p q n))))) by unfold sub; lib_ring]
    have x4 := ratPos.nn_add _ _ (ratPos.nn_add _ _ hX hX) (ratPos.nn_add _ _ hX hX)
    have w4 := ratPos.nn_add _ _ (ratPos.nn_add _ _ v2' v2') (ratPos.nn_add _ _ v2' v2')
    exact ratPos.nn_add _ _ a0 (ratPos.nn_add _ _ (ratPos.nn_mul _ _ x4 v1) (ratPos.nn_mul _ _ w4 u1))

/-- **Imaginary part**: T ≤ E² ⇒ Im(w_n²) = u v' + v' u is within E of q. -/
theorem im_close (p q : Q) (n : Nat) (E : Q) (hE : ratPos.nn E) (hT : le ratR ratPos (T p q n) (ratR.mul E E)) :
    Close ratR ratPos E (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) q := by
  obtain ⟨i1, i2⟩ := im_sq p q n
  have a := ratPos.nn_mul _ _ (ratPos.nn_add _ _ (u_facts p q n).1 (u_facts p q n).1) (v_facts p q n).1
  have h2 : le ratR ratPos (sub ratR (ratR.mul q q) (ratR.mul (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))
      (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)))) (ratR.mul E E) := le_trans ratR ratPos i1 hT
  have h1 : le ratR ratPos (sub ratR (ratR.mul (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))
      (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))) (ratR.mul q q)) (ratR.mul E E) := by
    unfold le
    rw [show sub ratR (ratR.mul E E) (sub ratR (ratR.mul (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))
      (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))) (ratR.mul q q)) =
      ratR.add (ratR.mul E E) (sub ratR (ratR.mul q q) (ratR.mul (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n))
      (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)))) by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ (ratPos.nn_sq E) i2
  unfold ww
  cases hs : sgnQ q with
  | true =>
    have c := rat_sq_close _ q E a (sgnQ_t q hs) hE h1 h2
    show Close ratR ratPos E (ratR.add (ratR.mul (uu p q n) (vv p q n)) (ratR.mul (vv p q n) (uu p q n))) q
    rw [show ratR.add (ratR.mul (uu p q n) (vv p q n)) (ratR.mul (vv p q n) (uu p q n)) =
      ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n) by lib_ring]
    exact c
  | false =>
    have c := rat_sq_close _ (ratR.neg q) E a (sgnQ_f q hs)
      hE (by rw [show ratR.mul (ratR.neg q) (ratR.neg q) = ratR.mul q q by lib_ring]; exact h1)
      (by rw [show ratR.mul (ratR.neg q) (ratR.neg q) = ratR.mul q q by lib_ring]; exact h2)
    show Close ratR ratPos E (ratR.add (ratR.mul (uu p q n) (ratR.neg (vv p q n))) (ratR.mul (ratR.neg (vv p q n)) (uu p q n))) q
    obtain ⟨c1, c2⟩ := c
    refine ⟨?_, ?_⟩
    · unfold le at c2 ⊢
      rw [show sub ratR (ratR.add (ratR.mul (uu p q n) (ratR.neg (vv p q n))) (ratR.mul (ratR.neg (vv p q n)) (uu p q n))) q =
        sub ratR (ratR.neg q) (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)) by unfold sub; lib_ring]
      exact c2
    · unfold le at c1 ⊢
      rw [show sub ratR q (ratR.add (ratR.mul (uu p q n) (ratR.neg (vv p q n))) (ratR.mul (ratR.neg (vv p q n)) (uu p q n))) =
        sub ratR (ratR.mul (ratR.add (uu p q n) (uu p q n)) (vv p q n)) (ratR.neg q) by unfold sub; lib_ring]
      exact c1

end LibCxRatSqrt2

#print axioms LibCxRatSqrt2.pos_eq_t
#print axioms LibCxRatSqrt2.pos_eq_f
#print axioms LibCxRatSqrt2.u_facts
#print axioms LibCxRatSqrt2.v_facts
#print axioms LibCxRatSqrt2.four_xy
#print axioms LibCxRatSqrt2.im_sq
#print axioms LibCxRatSqrt2.im_close
