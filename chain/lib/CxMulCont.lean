/-
  lib/CxMulCont.lean — T46 shared library: multiplication by a fixed real or complex number is continuous.
    bnd_pos                 B ≥ 0 ⇒ B + 1 ≠ 0, B + 1 ≥ 0
    closeR_mulC             |c_n| ≤ B, CloseR e x y (e ≥ 0) ⇒ CloseR ((B + 1) e) (c x) (c y)
    mulC_ed                 x ↦ c x is ε-δ continuous on the Cauchy reals (crSp)
    cx_mul_ed               z ↦ c z is ε-δ continuous on the complex numbers (CxMetric.cxSp)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxMetric

namespace LibCxMulCont
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCRealLim LibMetricTop LibCxReal LibCxMetric

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
theorem bnd_pos {B : R} (hB : P.nn B) : PosE K P (K.add B K.one) := by
  refine ⟨P.nn_add _ _ hB (LibOF.nn_one K P), fun h => h10 (F.antisymm _ (LibOF.nn_one K P) ?_)⟩
  have q : K.neg K.one = B := by
    have t : K.neg K.one = K.add B (K.neg (K.add B K.one)) := by lib_ring
    rw [t, h]; lib_ring
  rw [q]; exact hB

include h10 in
theorem closeR_mulC (c : CR K P) {B : R} (hB : P.nn B) (hc : ∀ n, Close K P B (c.1 n) K.zero) {e : R} (he : P.nn e)
    {x y : CR K P} (h : CloseR K P e x y) :
    CloseR K P (K.mul (K.add B K.one) e) ((crR K P F h10).mul c x) ((crR K P F h10).mul c y) := fun δ' hδ' => by
  have hB' := bnd_pos K P F h10 hB
  let δ := K.mul δ' (F.inv (K.add B K.one))
  have hi := F.mul_inv _ hB'.2
  have hδ : PosE K P δ := ⟨P.nn_mul _ _ hδ'.1 (LibOF.nn_inv K P F _ hB'.1 hB'.2), fun z => hδ'.2 (by
    have t : δ' = K.mul (K.add B K.one) δ := by
      show δ' = K.mul (K.add B K.one) (K.mul δ' (F.inv (K.add B K.one)))
      lib_lc K [hi] [K.neg δ']
    rw [t, z]; lib_ring)⟩
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun n hn => ?_⟩
  apply close_of_sub K P
  have m := close_mul K P F h10 (hc n) (close_sub K P (hN n hn))
  have e1 : K.mul (c.1 n) (sub K (x.1 n) (y.1 n)) = sub K (K.mul (c.1 n) (x.1 n)) (K.mul (c.1 n) (y.1 n)) := by
    unfold sub; lib_ring
  rw [e1] at m
  apply close_mono K P _ m
  show P.nn (sub K (K.add (K.mul (K.add B K.one) e) δ') (K.mul B (K.add e δ)))
  have q : sub K (K.add (K.mul (K.add B K.one) e) δ') (K.mul B (K.add e δ)) = K.add e δ := by
    show sub K (K.add (K.mul (K.add B K.one) e) δ') (K.mul B (K.add e (K.mul δ' (F.inv (K.add B K.one))))) = K.add e (K.mul δ' (F.inv (K.add B K.one)))
    unfold sub
    lib_lc K [hi] [K.neg δ']
  rw [q]; exact P.nn_add _ _ he hδ.1

include h10 in
/-- **Multiplication by a fixed real is continuous.** -/
theorem mulC_ed (c : CR K P) : CtsED K P (crSp K P F) (crSp K P F) (fun x => (crR K P F h10).mul c x) := fun x e he => by
  obtain ⟨B, hB, hc⟩ := bounded K P F h10 c.2
  have hB' := bnd_pos K P F h10 hB
  have hi := F.mul_inv _ hB'.2
  let d := K.mul e (F.inv (K.add B K.one))
  have ed : K.mul (K.add B K.one) d = e := by
    show K.mul (K.add B K.one) (K.mul e (F.inv (K.add B K.one))) = e
    lib_lc K [hi] [e]
  have hd : PosE K P d := ⟨P.nn_mul _ _ he.1 (LibOF.nn_inv K P F _ hB'.1 hB'.2), fun z => he.2 (by rw [← ed, z]; lib_ring)⟩
  refine ⟨d, hd, fun y hy => ?_⟩
  have t := closeR_mulC K P F h10 c hB hc hd.1 hy
  rw [ed] at t
  exact t

include h10 in
/-- **Multiplication by a fixed complex number is continuous.** -/
theorem cx_mul_ed (c : Cx K P) : CtsED K P (cxSp K P F) (cxSp K P F) (fun z => (cxR K P F h10).mul c z) := fun z e he => by
  obtain ⟨B1, hB1, hc1⟩ := bounded K P F h10 c.1.2
  obtain ⟨B2, hB2, hc2⟩ := bounded K P F h10 c.2.2
  let B := K.add B1 B2
  have hB : P.nn B := P.nn_add _ _ hB1 hB2
  have b1 : ∀ n, Close K P B (c.1.1 n) K.zero := fun n => close_mono K P (le_add_nn K P B1 hB2) (hc1 n)
  have b2 : ∀ n, Close K P B (c.2.1 n) K.zero := fun n => by
    have t : le K P B2 B := by
      show P.nn (sub K (K.add B1 B2) B2)
      have q : sub K (K.add B1 B2) B2 = B1 := by unfold sub; lib_ring
      rw [q]; exact hB1
    exact close_mono K P t (hc2 n)
  have hB' := bnd_pos K P F h10 hB
  have hi := F.mul_inv _ hB'.2
  have hh := half_pos K P F he
  let d := K.mul (half K P F e) (F.inv (K.add B K.one))
  have ed : K.mul (K.add B K.one) d = half K P F e := by
    show K.mul (K.add B K.one) (K.mul (half K P F e) (F.inv (K.add B K.one))) = _
    lib_lc K [hi] [half K P F e]
  have hd : PosE K P d := ⟨P.nn_mul _ _ hh.1 (LibOF.nn_inv K P F _ hB'.1 hB'.2), fun z => hh.2 (by rw [← ed, z]; lib_ring)⟩
  refine ⟨d, hd, fun w hw => ?_⟩
  have m11 := closeR_mulC K P F h10 c.1 hB b1 hd.1 hw.1
  have m22 := closeR_mulC K P F h10 c.2 hB b2 hd.1 hw.2
  have m12 := closeR_mulC K P F h10 c.1 hB b1 hd.1 hw.2
  have m21 := closeR_mulC K P F h10 c.2 hB b2 hd.1 hw.1
  rw [ed] at m11 m22 m12 m21
  have r1 := closeR_add K P F h10 m11 (closeR_neg K P F h10 m22)
  have r2 := closeR_add K P F h10 m12 m21
  rw [half_add K P F he] at r1 r2
  exact ⟨r1, r2⟩

end LibCxMulCont

#print axioms LibCxMulCont.bnd_pos
#print axioms LibCxMulCont.closeR_mulC
#print axioms LibCxMulCont.mulC_ed
#print axioms LibCxMulCont.cx_mul_ed
