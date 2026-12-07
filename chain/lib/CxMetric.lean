/-
  lib/CxMetric.lean — T46 shared library: the complex numbers (CxReal.Cx = pairs of Cauchy reals) as a closeness
  space (sup norm: both components within e), and continuity of the basic operations.
    cxSp                    ESp on Cx: near e z w := CloseR e z.1 w.1 ∧ CloseR e z.2 w.2
    ofReal_ed               x ↦ (x, 0) is ε-δ continuous (crSp → cxSp)
    re_ed, im_ed            real and imaginary parts are continuous
    conj_ed                 conjugation is continuous
    neg_ed                  z ↦ −z is continuous
    add_ed                  z ↦ z + c is continuous
    sconv_cx                z_n → z in cxSp ↔ both components converge (SeqCont)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SeqCont
import lib.CxReal

namespace LibCxMetric
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCRealLim LibMetricTop LibCxReal LibSeqCont

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- The complex numbers with the sup closeness. -/
def cxSp : ESp K P (Cx K P) where
  near e z w := CloseR K P e z.1 w.1 ∧ CloseR K P e z.2 w.2
  refl _ z he := ⟨closeR_refl K P he z.1, closeR_refl K P he z.2⟩
  symm _ _ _ h := ⟨closeR_symm K P h.1, closeR_symm K P h.2⟩
  tri _ _ _ _ _ h1 h2 := ⟨closeR_tri K P F h1.1 h2.1, closeR_tri K P F h1.2 h2.2⟩
  mono _ _ _ _ h c := ⟨closeR_mono K P h c.1, closeR_mono K P h c.2⟩

theorem ofReal_ed : CtsED K P (crSp K P F) (cxSp K P F) (ofReal K P F h10) := fun _ e he =>
  ⟨e, he, fun _ hy => ⟨hy, closeR_refl K P he.1 _⟩⟩

theorem re_ed : CtsED K P (cxSp K P F) (crSp K P F) (fun z => z.1) := fun _ e he => ⟨e, he, fun _ hy => hy.1⟩

theorem im_ed : CtsED K P (cxSp K P F) (crSp K P F) (fun z => z.2) := fun _ e he => ⟨e, he, fun _ hy => hy.2⟩

theorem conj_ed : CtsED K P (cxSp K P F) (cxSp K P F) (conj K P F h10) := fun _ e he =>
  ⟨e, he, fun _ hy => ⟨hy.1, closeR_neg K P F h10 hy.2⟩⟩

theorem neg_ed : CtsED K P (cxSp K P F) (cxSp K P F) ((cxR K P F h10).neg) := fun _ e he =>
  ⟨e, he, fun _ hy => ⟨closeR_neg K P F h10 hy.1, closeR_neg K P F h10 hy.2⟩⟩

theorem add_zero' (e : R) : K.add e K.zero = e := by lib_ring

theorem add_ed (c : Cx K P) : CtsED K P (cxSp K P F) (cxSp K P F) (fun z => (cxR K P F h10).add z c) := fun _ e he =>
  ⟨e, he, fun _ hy => by
    have a1 := closeR_add K P F h10 hy.1 (closeR_refl K P P.nn_zero c.1)
    have a2 := closeR_add K P F h10 hy.2 (closeR_refl K P P.nn_zero c.2)
    rw [add_zero'] at a1 a2
    exact ⟨a1, a2⟩⟩

/-- Complex sequences converge iff both components do. -/
theorem sconv_cx (Z : Nat → Cx K P) (z : Cx K P) :
    SConv K P (cxSp K P F) Z z ↔ (Conv K P (fun n => (Z n).1) z.1 ∧ Conv K P (fun n => (Z n).2) z.2) := by
  refine ⟨fun h => ⟨fun e he => ?_, fun e he => ?_⟩, fun ⟨h1, h2⟩ e he => ?_⟩
  · obtain ⟨N, hN⟩ := h e he; exact ⟨N, fun n hn => (hN n hn).1⟩
  · obtain ⟨N, hN⟩ := h e he; exact ⟨N, fun n hn => (hN n hn).2⟩
  · obtain ⟨N1, k1⟩ := h1 e he
    obtain ⟨N2, k2⟩ := h2 e he
    exact ⟨N1 + N2, fun n hn => ⟨k1 n (le_l hn), k2 n (le_r hn)⟩⟩

end LibCxMetric

#print axioms LibCxMetric.cxSp
#print axioms LibCxMetric.ofReal_ed
#print axioms LibCxMetric.re_ed
#print axioms LibCxMetric.im_ed
#print axioms LibCxMetric.conj_ed
#print axioms LibCxMetric.neg_ed
#print axioms LibCxMetric.add_zero'
#print axioms LibCxMetric.add_ed
#print axioms LibCxMetric.sconv_cx
