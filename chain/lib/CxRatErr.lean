/-
  lib/CxRatErr.lean — T46 shared library: error of the rational approximate complex square root at one index
  (G3080c4(iv), part 1). If the gaps of S, X, Y and T are at most δ² (0 ≤ δ ≤ 1), then |w_n² − (p + qi)|² ≤ 5δ².
    h_sq_le                  H² ≤ 1 and (S − r²)H² ≤ gap S
    x_err, y_err             0 ≤ X − x ≤ δ,  0 ≤ Y − y ≤ δ
    ww_re                    Re(w_n²) = u² − v²
    sq_of_close              |t| ≤ c ⇒ t² ≤ c²
    err_at                   |w_n² − (p, q)|² ≤ 5δ²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxBranch3

namespace LibCxRatErr
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibSqrtSeq LibSqrtLip LibIVTRoot LibCxSqrtQ LibCxRatSqrt LibCxRatSqrt2
  LibCxBranch LibSqUniq

theorem one_sub_hh : ratPos.nn (sub ratR ratR.one (ratR.mul H H)) := by
  have hn : ratPos.nn H := hv_nn ratR ratPos ratOF LibRat.one_ne_zero
  rw [show sub ratR ratR.one (ratR.mul H H) = ratR.mul (castN ratR 3) (ratR.mul H H) by
    unfold sub; lib_lc ratR [hh1] [ratR.neg (ratR.add ratR.one (ratR.add H H))]]
  exact ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 3) (ratPos.nn_sq H)

theorem h_sq_le (p q : Q) (n : Nat) :
    le ratR ratPos (ratR.mul (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))) (ratR.mul H H)) (gap (sS p q) n) := by
  obtain ⟨_, h2, h3⟩ := lo_facts (sS p q) (sS_nn p q) n
  unfold le at h2 h3 ⊢
  rw [show sub ratR (gap (sS p q) n) (ratR.mul (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))) (ratR.mul H H)) =
    ratR.add (sub ratR (gap (sS p q) n) (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))))
      (ratR.mul (sub ratR (sS p q) (ratR.mul (rr p q n) (rr p q n))) (sub ratR ratR.one (ratR.mul H H))) by unfold sub; lib_ring]
  exact ratPos.nn_add _ _ h3 (ratPos.nn_mul _ _ h2 one_sub_hh)

theorem x_err (p q : Q) (n : Nat) (δ : Q) (hδ : ratPos.nn δ) (h1 : le ratR ratPos (gap (sS p q) n) (ratR.mul δ δ)) :
    ratPos.nn (sub ratR (X p q n) (xP p q n)) ∧ le ratR ratPos (sub ratR (X p q n) (xP p q n)) δ := by
  have hr := (lo_facts (sS p q) (sS_nn p q) n).1
  have hg : ratPos.nn (gap (sS p q) n) := by
    have t := ratPos.nn_add _ _ (lo_facts (sS p q) (sS_nn p q) n).2.2 (lo_facts (sS p q) (sS_nn p q) n).2.1
    rw [show ratR.add (sub ratR (gap (sS p q) n) (sub ratR (sS p q) (ratR.mul (sqLo (sS p q) n) (sqLo (sS p q) n))))
      (sub ratR (sS p q) (ratR.mul (sqLo (sS p q) n) (sqLo (sS p q) n))) = gap (sS p q) n by unfold sub; lib_ring] at t
    exact t
  obtain ⟨e1, e2⟩ := posQ_err (xP p q n) (gap (sS p q) n) hg
    (fun hx => le_trans ratR ratPos (neg_part (rr p q n) p q hr hx) (h_sq_le p q n))
  exact ⟨e1, LibSqLe.le_of_sq_le ratR ratPos ratOF hδ (le_trans ratR ratPos e2 h1)⟩

theorem sS_neg (p q : Q) : sS (ratR.neg p) q = sS p q := by unfold sS; lib_ring

theorem y_err (p q : Q) (n : Nat) (δ : Q) (hδ : ratPos.nn δ) (h1 : le ratR ratPos (gap (sS p q) n) (ratR.mul δ δ)) :
    ratPos.nn (sub ratR (Y p q n) (yM p q n)) ∧ le ratR ratPos (sub ratR (Y p q n) (yM p q n)) δ := by
  have hr := (lo_facts (sS p q) (sS_nn p q) n).1
  have hg : ratPos.nn (gap (sS p q) n) := by
    have t := ratPos.nn_add _ _ (lo_facts (sS p q) (sS_nn p q) n).2.2 (lo_facts (sS p q) (sS_nn p q) n).2.1
    rw [show ratR.add (sub ratR (gap (sS p q) n) (sub ratR (sS p q) (ratR.mul (sqLo (sS p q) n) (sqLo (sS p q) n))))
      (sub ratR (sS p q) (ratR.mul (sqLo (sS p q) n) (sqLo (sS p q) n))) = gap (sS p q) n by unfold sub; lib_ring] at t
    exact t
  obtain ⟨e1, e2⟩ := posQ_err (yM p q n) (gap (sS p q) n) hg
    (fun hy => by
      have t := neg_part (rr p q n) (ratR.neg p) q hr hy
      rw [sS_neg] at t
      exact le_trans ratR ratPos t (h_sq_le p q n))
  exact ⟨e1, LibSqLe.le_of_sq_le ratR ratPos ratOF hδ (le_trans ratR ratPos e2 h1)⟩

theorem add_le2 {a b c d : Q} (h1 : le ratR ratPos a b) (h2 : le ratR ratPos c d) :
    le ratR ratPos (ratR.add a c) (ratR.add b d) := by
  unfold le at h1 h2 ⊢
  rw [show sub ratR (ratR.add b d) (ratR.add a c) = ratR.add (sub ratR b a) (sub ratR d c) by unfold sub; lib_ring]
  exact ratPos.nn_add _ _ h1 h2

theorem ww_re (p q : Q) (n : Nat) :
    (cm (ww p q n) (ww p q n)).1 = sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n)) := by
  unfold cm ww
  cases sgnQ q with
  | true => rfl
  | false =>
    show sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (ratR.neg (vv p q n)) (ratR.neg (vv p q n))) = _
    unfold sub; lib_ring

theorem sq_of_close {t c : Q} (h1 : le ratR ratPos t c) (h2 : le ratR ratPos (ratR.neg t) c) :
    le ratR ratPos (ratR.mul t t) (ratR.mul c c) := by
  unfold le at h1 h2 ⊢
  rw [show sub ratR (ratR.mul c c) (ratR.mul t t) = ratR.mul (sub ratR c t) (sub ratR c (ratR.neg t)) by unfold sub; lib_ring]
  exact ratPos.nn_mul _ _ h1 h2

/-- **Error at one index.** -/
theorem err_at (p q : Q) (n : Nat) (δ : Q) (hδ : ratPos.nn δ) (hδ1 : le ratR ratPos δ ratR.one)
    (hS : le ratR ratPos (gap (sS p q) n) (ratR.mul δ δ)) (hX : le ratR ratPos (gap (X p q n) n) (ratR.mul δ δ))
    (hY : le ratR ratPos (gap (Y p q n) n) (ratR.mul δ δ)) (hT : le ratR ratPos (T p q n) (ratR.mul δ δ)) :
    le ratR ratPos (nq (cs (cm (ww p q n) (ww p q n)) (p, q))) (ratR.mul (castN ratR 5) (ratR.mul δ δ)) := by
  obtain ⟨x0, x1⟩ := x_err p q n δ hδ hS
  obtain ⟨y0, y1⟩ := y_err p q n δ hδ hS
  obtain ⟨_, u1, u2⟩ := u_facts p q n
  obtain ⟨_, v1, v2⟩ := v_facts p q n
  have up := re_up (uu p q n) (vv p q n) (X p q n) (Y p q n) (xP p q n) (yM p q n) p (gap (Y p q n) n) δ (xy_diff p q n) u1 v2 x1 y0
  have dn := re_dn (uu p q n) (vv p q n) (X p q n) (Y p q n) (xP p q n) (yM p q n) p (gap (X p q n) n) δ (xy_diff p q n) u2 v1 y1 x0
  have dd : le ratR ratPos (ratR.mul δ δ) δ := by
    unfold le at hδ1 ⊢
    rw [show sub ratR δ (ratR.mul δ δ) = ratR.mul δ (sub ratR ratR.one δ) by unfold sub; lib_ring]
    exact ratPos.nn_mul _ _ hδ hδ1
  have re1 : le ratR ratPos (sub ratR (sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n))) p) (ratR.add δ δ) :=
    le_trans ratR ratPos up (add_le2 (le_trans ratR ratPos hY dd) (le_refl ratR ratPos δ))
  have re2 : le ratR ratPos (ratR.neg (sub ratR (sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n))) p)) (ratR.add δ δ) := by
    rw [show ratR.neg (sub ratR (sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n))) p) =
      sub ratR p (sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n))) by unfold sub; lib_ring]
    exact le_trans ratR ratPos dn (add_le2 (le_trans ratR ratPos hX dd) (le_refl ratR ratPos δ))
  have im := im_close p q n δ hδ hT
  have s1 := sq_of_close re1 re2
  have s2 := sq_of_close im.1 (by
    rw [show ratR.neg (sub ratR (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) q) =
      sub ratR q (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) by unfold sub; lib_ring]
    exact im.2)
  show le ratR ratPos (ratR.add (ratR.mul (sub ratR (cm (ww p q n) (ww p q n)).1 p) (sub ratR (cm (ww p q n) (ww p q n)).1 p))
    (ratR.mul (sub ratR (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) q)
      (sub ratR (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) q))) _
  rw [ww_re]
  unfold le at s1 s2 ⊢
  rw [show sub ratR (ratR.mul (castN ratR 5) (ratR.mul δ δ))
      (ratR.add (ratR.mul (sub ratR (sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n))) p)
        (sub ratR (sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n))) p))
      (ratR.mul (sub ratR (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) q)
        (sub ratR (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) q))) =
    ratR.add (sub ratR (ratR.mul (ratR.add δ δ) (ratR.add δ δ))
        (ratR.mul (sub ratR (sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n))) p)
          (sub ratR (sub ratR (ratR.mul (uu p q n) (uu p q n)) (ratR.mul (vv p q n) (vv p q n))) p)))
      (sub ratR (ratR.mul δ δ)
        (ratR.mul (sub ratR (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) q)
          (sub ratR (ratR.add (ratR.mul (ww p q n).1 (ww p q n).2) (ratR.mul (ww p q n).2 (ww p q n).1)) q))) by
    unfold sub; lib_ring]
  exact ratPos.nn_add _ _ s1 s2

end LibCxRatErr

#print axioms LibCxRatErr.one_sub_hh
#print axioms LibCxRatErr.h_sq_le
#print axioms LibCxRatErr.x_err
#print axioms LibCxRatErr.sS_neg
#print axioms LibCxRatErr.y_err
#print axioms LibCxRatErr.add_le2
#print axioms LibCxRatErr.ww_re
#print axioms LibCxRatErr.sq_of_close
#print axioms LibCxRatErr.err_at
