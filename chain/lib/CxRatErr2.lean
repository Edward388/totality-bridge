/-
  lib/CxRatErr2.lean — T46 shared library: the error of the rational approximate complex square roots of a bounded
  sequence p_n + q_n i tends to 0 (G3080c4(iv), part 2).
    KB, GB, DB               1 + 2B² + B,  (2 + 2KB)(1 + KB),  GB (1 + 8KB)
    sS_le, x_le, y_le        S, X, Y ≤ KB when |p|, |q| ≤ B
    gap_mono                 A ≤ K ⇒ gap A n ≤ (2 + 2K)(1 + K)·2^{-n}
    gaps_le                  gap S, gap X, gap Y, T ≤ DB·2^{-n}
    err_small                |p_n|, |q_n| ≤ B ⇒ ∀ η > 0, ∃ N, n ≥ N ⇒ |w_n² − (p_n, q_n)|² ≤ η
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxRatErr
import lib.RatArch

namespace LibCxRatErr2
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibSqrtSeq LibSqrtLip LibIVTRoot LibCxSqrtQ LibCxRatSqrt LibCxRatSqrt2
  LibCxBranch LibCxRatErr

abbrev hp (n : Nat) : Q := LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n
def KB (B : Q) : Q := ratR.add (ratR.add ratR.one (ratR.add (ratR.mul B B) (ratR.mul B B))) B
def GB (B : Q) : Q := ratR.mul (ratR.add (top (KB B)) (top (KB B))) (top (KB B))
def DB (B : Q) : Q := ratR.mul (GB B) (ratR.add ratR.one (ratR.mul (castN ratR 8) (KB B)))

theorem hnn : ratPos.nn H := hv_nn ratR ratPos ratOF LibRat.one_ne_zero

theorem KB_nn {B : Q} (hB : ratPos.nn B) : ratPos.nn (KB B) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) (ratPos.nn_add _ _ (ratPos.nn_sq B) (ratPos.nn_sq B))) hB

theorem top_nn {A : Q} (hA : ratPos.nn A) : ratPos.nn (top A) := ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) hA

theorem GB_nn {B : Q} (hB : ratPos.nn B) : ratPos.nn (GB B) :=
  ratPos.nn_mul _ _ (ratPos.nn_add _ _ (top_nn (KB_nn hB)) (top_nn (KB_nn hB))) (top_nn (KB_nn hB))

theorem DB_nn {B : Q} (hB : ratPos.nn B) : ratPos.nn (DB B) :=
  ratPos.nn_mul _ _ (GB_nn hB) (ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 8) (KB_nn hB)))

theorem sS_le {p q B : Q} (hp' : Close ratR ratPos B p ratR.zero) (hq : Close ratR ratPos B q ratR.zero) :
    le ratR ratPos (sS p q) (ratR.add (ratR.mul B B) (ratR.mul B B)) := by
  have a := sq_of_close (t := p) (by have t := hp'.1; unfold le at t ⊢; rw [show sub ratR p ratR.zero = p by unfold sub; lib_ring] at t; exact t)
    (by have t := hp'.2; unfold le at t ⊢; rw [show sub ratR ratR.zero p = ratR.neg p by unfold sub; lib_ring] at t; exact t)
  have b := sq_of_close (t := q) (by have t := hq.1; unfold le at t ⊢; rw [show sub ratR q ratR.zero = q by unfold sub; lib_ring] at t; exact t)
    (by have t := hq.2; unfold le at t ⊢; rw [show sub ratR ratR.zero q = ratR.neg q by unfold sub; lib_ring] at t; exact t)
  exact add_le2 a b

theorem posQ_le {x K : Q} (hK : ratPos.nn K) (hx : le ratR ratPos x K) : le ratR ratPos (posQ x) K := by
  unfold posQ
  cases sgnQ x with
  | true => exact hx
  | false => show ratPos.nn (sub ratR K ratR.zero); rw [show sub ratR K ratR.zero = K by unfold sub; lib_ring]; exact hK

theorem half_le {s K : Q} (hK : ratPos.nn K) (hs : le ratR ratPos s K) : le ratR ratPos (ratR.mul s H) K := by
  unfold le at hs ⊢
  rw [show sub ratR K (ratR.mul s H) = ratR.add (ratR.mul (sub ratR K s) H) (ratR.mul K H) by
    unfold sub; lib_lc ratR [hh1] [ratR.neg K]]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ hs hnn) (ratPos.nn_mul _ _ hK hnn)

theorem r_le {p q B : Q} (n : Nat) (hp' : Close ratR ratPos B p ratR.zero) (hq : Close ratR ratPos B q ratR.zero) :
    le ratR ratPos (rr p q n) (ratR.add ratR.one (ratR.add (ratR.mul B B) (ratR.mul B B))) := by
  obtain ⟨_, i2, i3, _, _, _⟩ := sq_bracket (sS p q) (sS_nn p q) n
  have t := le_trans ratR ratPos i2 i3
  refine le_trans ratR ratPos t ?_
  unfold top; exact add_le2 (le_refl ratR ratPos _) (sS_le hp' hq)

theorem x_le {p q B : Q} (n : Nat) (hB : ratPos.nn B) (hp' : Close ratR ratPos B p ratR.zero) (hq : Close ratR ratPos B q ratR.zero) :
    le ratR ratPos (X p q n) (KB B) := by
  refine posQ_le (KB_nn hB) (half_le (KB_nn hB) ?_)
  have t := hp'.1; unfold le at t
  rw [show sub ratR p ratR.zero = p by unfold sub; lib_ring] at t
  exact add_le2 (r_le n hp' hq) (show le ratR ratPos p B by unfold le; rw [show sub ratR B p = sub ratR B (sub ratR p ratR.zero) by unfold sub; lib_ring]; exact hp'.1)

theorem y_le {p q B : Q} (n : Nat) (hB : ratPos.nn B) (hp' : Close ratR ratPos B p ratR.zero) (hq : Close ratR ratPos B q ratR.zero) :
    le ratR ratPos (Y p q n) (KB B) := by
  refine posQ_le (KB_nn hB) (half_le (KB_nn hB) ?_)
  exact add_le2 (r_le n hp' hq) (show le ratR ratPos (ratR.neg p) B by
    unfold le; rw [show sub ratR B (ratR.neg p) = sub ratR B (sub ratR ratR.zero p) by unfold sub; lib_ring]; exact hp'.2)

theorem S_le_KB {p q B : Q} (hB : ratPos.nn B) (hp' : Close ratR ratPos B p ratR.zero) (hq : Close ratR ratPos B q ratR.zero) :
    le ratR ratPos (sS p q) (KB B) := by
  refine le_trans ratR ratPos (sS_le hp' hq) ?_
  unfold le KB
  rw [show sub ratR (ratR.add (ratR.add ratR.one (ratR.add (ratR.mul B B) (ratR.mul B B))) B) (ratR.add (ratR.mul B B) (ratR.mul B B)) =
    ratR.add ratR.one B by unfold sub; lib_ring]
  exact ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) hB

theorem gap_mono {A K : Q} (hA : ratPos.nn A) (hAK : le ratR ratPos A K) (n : Nat) :
    le ratR ratPos (gap A n) (ratR.mul (ratR.mul (ratR.add (top K) (top K)) (top K)) (hp n)) := by
  refine le_trans ratR ratPos (gap_le A hA n) ?_
  unfold le at hAK ⊢
  have hK := ratPos.nn_add _ _ hA hAK
  rw [show ratR.add A (sub ratR K A) = K by unfold sub; lib_ring] at hK
  rw [show sub ratR (ratR.mul (ratR.mul (ratR.add (top K) (top K)) (top K)) (hp n)) (ratR.mul (ratR.add (top A) (top A)) (ratR.mul (top A) (hp n))) =
    ratR.mul (ratR.add (hp n) (hp n)) (ratR.mul (sub ratR K A) (ratR.add (top K) (top A))) by unfold sub top; lib_ring]
  have h := LibGeomCauchy.pw_nn ratR ratPos hnn n
  exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ h h) (ratPos.nn_mul _ _ hAK (ratPos.nn_add _ _ (top_nn hK) (top_nn hA)))

theorem G_le_D {B : Q} (hB : ratPos.nn B) (n : Nat) : le ratR ratPos (ratR.mul (GB B) (hp n)) (ratR.mul (DB B) (hp n)) := by
  unfold le DB
  rw [show sub ratR (ratR.mul (ratR.mul (GB B) (ratR.add ratR.one (ratR.mul (castN ratR 8) (KB B)))) (hp n)) (ratR.mul (GB B) (hp n)) =
    ratR.mul (ratR.mul (GB B) (hp n)) (ratR.mul (castN ratR 8) (KB B)) by unfold sub; lib_ring]
  exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (GB_nn hB) (LibGeomCauchy.pw_nn ratR ratPos hnn n))
    (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 8) (KB_nn hB))

/-- **All four gaps ≤ DB·2^{-n}.** -/
theorem gaps_le {p q B : Q} (n : Nat) (hB : ratPos.nn B) (hp' : Close ratR ratPos B p ratR.zero) (hq : Close ratR ratPos B q ratR.zero) :
    le ratR ratPos (gap (sS p q) n) (ratR.mul (DB B) (hp n)) ∧ le ratR ratPos (gap (X p q n) n) (ratR.mul (DB B) (hp n)) ∧
      le ratR ratPos (gap (Y p q n) n) (ratR.mul (DB B) (hp n)) ∧ le ratR ratPos (LibCxRatSqrt2.T p q n) (ratR.mul (DB B) (hp n)) := by
  have gS := gap_mono (sS_nn p q) (S_le_KB hB hp' hq) n
  have gX := gap_mono (posQ_nn _) (x_le n hB hp' hq) n
  have gY := gap_mono (posQ_nn _) (y_le n hB hp' hq) n
  have xl := x_le n hB hp' hq
  have yl := y_le n hB hp' hq
  have GD := G_le_D hB n
  refine ⟨le_trans ratR ratPos gS GD, le_trans ratR ratPos gX GD, le_trans ratR ratPos gY GD, ?_⟩
  unfold le at gS gX gY xl yl ⊢
  unfold LibCxRatSqrt2.T DB GB at *
  have hX := posQ_nn (xP p q n)
  have hY := posQ_nn (yM p q n)
  have hg1 : ratPos.nn (gap (X p q n) n) := by
    have t := ratPos.nn_add _ _ (u_facts p q n).2.2 (u_facts p q n).2.1
    rw [show ratR.add (sub ratR (gap (X p q n) n) (sub ratR (X p q n) (ratR.mul (uu p q n) (uu p q n))))
      (sub ratR (X p q n) (ratR.mul (uu p q n) (uu p q n))) = gap (X p q n) n by unfold sub; lib_ring] at t
    exact t
  have hg2 : ratPos.nn (gap (Y p q n) n) := by
    have t := ratPos.nn_add _ _ (v_facts p q n).2.2 (v_facts p q n).2.1
    rw [show ratR.add (sub ratR (gap (Y p q n) n) (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n))))
      (sub ratR (Y p q n) (ratR.mul (vv p q n) (vv p q n))) = gap (Y p q n) n by unfold sub; lib_ring] at t
    exact t
  have Gn := ratPos.nn_mul _ _ (GB_nn hB) (LibGeomCauchy.pw_nn ratR ratPos hnn n)
  unfold GB at Gn
  rw [show sub ratR (ratR.mul (ratR.mul (ratR.mul (ratR.add (top (KB B)) (top (KB B))) (top (KB B))) (ratR.add ratR.one (ratR.mul (castN ratR 8) (KB B)))) (hp n))
      (ratR.add (gap (sS p q) n) (ratR.add (ratR.mul (ratR.add (X p q n) (X p q n)) (ratR.add (gap (Y p q n) n) (gap (Y p q n) n)))
        (ratR.mul (ratR.add (Y p q n) (Y p q n)) (ratR.add (gap (X p q n) n) (gap (X p q n) n))))) =
    ratR.add (sub ratR (ratR.mul (ratR.mul (ratR.add (top (KB B)) (top (KB B))) (top (KB B))) (hp n)) (gap (sS p q) n))
      (ratR.add (ratR.mul (ratR.mul (castN ratR 4) (X p q n)) (sub ratR (ratR.mul (ratR.mul (ratR.add (top (KB B)) (top (KB B))) (top (KB B))) (hp n)) (gap (Y p q n) n)))
      (ratR.add (ratR.mul (ratR.mul (castN ratR 4) (Y p q n)) (sub ratR (ratR.mul (ratR.mul (ratR.add (top (KB B)) (top (KB B))) (top (KB B))) (hp n)) (gap (X p q n) n)))
      (ratR.add (ratR.mul (ratR.mul (castN ratR 4) (sub ratR (KB B) (X p q n))) (ratR.mul (ratR.mul (ratR.add (top (KB B)) (top (KB B))) (top (KB B))) (hp n)))
        (ratR.mul (ratR.mul (castN ratR 4) (sub ratR (KB B) (Y p q n))) (ratR.mul (ratR.mul (ratR.add (top (KB B)) (top (KB B))) (top (KB B))) (hp n)))))) by
    unfold sub; lib_ring]
  have c4 := LibOF.nn_castN ratR ratPos 4
  exact ratPos.nn_add _ _ gS (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ c4 hX) gY)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ c4 hY) gX)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ c4 xl) Gn) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ c4 yl) Gn))))

theorem hp_pos : ∀ n, PosE ratR ratPos (hp n)
  | 0 => ⟨LibOF.nn_one ratR ratPos, LibRat.one_ne_zero⟩
  | n + 1 => LibSConvRecip.posE_mul ratR ratPos ratOF (hp_pos n) ⟨hnn, fun h0 => LibRat.one_ne_zero (by
      rw [← hh1, show H = ratR.zero from h0]; lib_ring)⟩

theorem hp_le_one (n : Nat) : le ratR ratPos (hp n) ratR.one := by
  have t := pw_mono ratR ratPos ratOF LibRat.one_ne_zero ratR.one (LibOF.nn_one ratR ratPos) 0 n
  rw [show 0 + n = n from Nat.zero_add n] at t
  unfold le at t ⊢
  rw [show sub ratR ratR.one (hp n) = sub ratR (ratR.mul ratR.one (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) 0))
    (ratR.mul ratR.one (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n)) by
    show sub ratR ratR.one (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n) =
      sub ratR (ratR.mul ratR.one ratR.one) (ratR.mul ratR.one (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n))
    unfold sub; lib_ring]
  exact t

/-- **The error tends to 0** for a bounded sequence of inputs. -/
theorem err_small (a b : Nat → Q) (B : Q) (hB : ratPos.nn B)
    (ha : ∀ n, Close ratR ratPos B (a n) ratR.zero) (hb : ∀ n, Close ratR ratPos B (b n) ratR.zero) :
    ∀ η, PosE ratR ratPos η → ∃ N, ∀ n, N ≤ n →
      le ratR ratPos (nq (cs (cm (ww (a n) (b n) n) (ww (a n) (b n) n)) (a n, b n))) η := by
  intro η he
  obtain ⟨k, hk⟩ := pw_small ratR ratPos ratOF LibRat.one_ne_zero LibRatArch.rat_arch (castN ratR 5) (LibOF.nn_castN ratR ratPos 5) he
  have h5 := hk k (Nat.le_refl k)
  have hδ := (hp_pos k).1
  have hδ1 := hp_le_one k
  have he2 : PosE ratR ratPos (ratR.mul (hp k) (hp k)) := LibSConvRecip.posE_mul ratR ratPos ratOF (hp_pos k) (hp_pos k)
  obtain ⟨N, hN⟩ := pw_small ratR ratPos ratOF LibRat.one_ne_zero LibRatArch.rat_arch (DB B) (DB_nn hB) he2
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := gaps_le n hB (ha n) (hb n)
  have d := hN n hn
  have e := err_at (a n) (b n) n (hp k) hδ hδ1 (le_trans ratR ratPos g1 d) (le_trans ratR ratPos g2 d)
    (le_trans ratR ratPos g3 d) (le_trans ratR ratPos g4 d)
  refine le_trans ratR ratPos e (le_trans ratR ratPos ?_ h5)
  unfold le at hδ1 ⊢
  rw [show sub ratR (ratR.mul (castN ratR 5) (hp k)) (ratR.mul (castN ratR 5) (ratR.mul (hp k) (hp k))) =
    ratR.mul (ratR.mul (castN ratR 5) (hp k)) (sub ratR ratR.one (hp k)) by unfold sub; lib_ring]
  exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 5) hδ) hδ1

end LibCxRatErr2

#print axioms LibCxRatErr2.hnn
#print axioms LibCxRatErr2.KB_nn
#print axioms LibCxRatErr2.top_nn
#print axioms LibCxRatErr2.GB_nn
#print axioms LibCxRatErr2.DB_nn
#print axioms LibCxRatErr2.sS_le
#print axioms LibCxRatErr2.posQ_le
#print axioms LibCxRatErr2.half_le
#print axioms LibCxRatErr2.r_le
#print axioms LibCxRatErr2.x_le
#print axioms LibCxRatErr2.y_le
#print axioms LibCxRatErr2.S_le_KB
#print axioms LibCxRatErr2.gap_mono
#print axioms LibCxRatErr2.G_le_D
#print axioms LibCxRatErr2.gaps_le
#print axioms LibCxRatErr2.hp_pos
#print axioms LibCxRatErr2.hp_le_one
#print axioms LibCxRatErr2.err_small
