/-
  lib/SConvRecip.lean — T46 shared library: limits of reciprocals in an ordered field (SeqCont.SConv in kSp), 1 ≠ 0.
    posE_mul                a, b > 0 ⇒ a b > 0
    eventually_ge           x_n → L, c ≤ L, c > 0 ⇒ x_n ≥ c/2 for all large n
    sconv_inv               x_n → L, c ≤ L, c > 0 ⇒ 1/x_n → 1/L
    sconv_div               moreover y_n → M ⇒ y_n/x_n → M/L
  (CRealInv.inv_close: e ≤ a, b and |a − b| ≤ ε e² ⇒ |1/a − 1/b| ≤ ε.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvField
import lib.CRealInv

namespace LibSConvRecip
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvField

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F in
theorem posE_mul {a b : R} (ha : PosE K P a) (hb : PosE K P b) : PosE K P (K.mul a b) := by
  refine ⟨P.nn_mul _ _ ha.1 hb.1, fun z => ha.2 ?_⟩
  have hi := F.mul_inv b hb.2
  lib_lc K [hi, z] [K.neg a, F.inv b]

include F in
/-- A convergent sequence with limit L ≥ c > 0 is eventually ≥ c/2. -/
theorem eventually_ge {x : Nat → R} {L c : R} (hc : PosE K P c) (hcL : le K P c L) (hx : SConv K P (kSp K P) x L) :
    ∃ N, ∀ n, N ≤ n → le K P (LibCauchy.half K P F c) (x n) := by
  obtain ⟨N, hN⟩ := hx _ (half_pos K P F hc)
  refine ⟨N, fun n hn => ?_⟩
  have h2 : le K P (sub K L (x n)) (LibCauchy.half K P F c) := (hN n hn).2
  have ha := half_add K P F hc
  show P.nn (sub K (x n) (LibCauchy.half K P F c))
  have q : sub K (x n) (LibCauchy.half K P F c)
      = K.add (sub K L c) (sub K (LibCauchy.half K P F c) (sub K L (x n))) := by
    unfold sub
    lib_lc K [ha] [K.neg K.one]
  rw [q]; exact P.nn_add _ _ hcL h2

include F in
/-- **Limit of reciprocals.** -/
theorem sconv_inv {x : Nat → R} {L c : R} (hc : PosE K P c) (hcL : le K P c L) (hx : SConv K P (kSp K P) x L) :
    SConv K P (kSp K P) (fun n => F.inv (x n)) (F.inv L) := fun ε hε => by
  let e := LibCauchy.half K P F c
  have he : PosE K P e := half_pos K P F hc
  have heL : le K P e L := by
    have ha := half_add K P F hc
    refine le_trans K P ?_ hcL
    show P.nn (sub K c (LibCauchy.half K P F c))
    have q : sub K c (LibCauchy.half K P F c) = LibCauchy.half K P F c := by
      unfold sub; lib_lc K [ha] [K.neg K.one]
    rw [q]; exact he.1
  obtain ⟨N1, h1⟩ := eventually_ge K P F hc hcL hx
  obtain ⟨N2, h2⟩ := hx _ (posE_mul K P F hε (posE_mul K P F he he))
  refine ⟨N1 + N2, fun n hn => ?_⟩
  exact LibCRealInv.inv_close K P F he hε (h1 n (le_shift hn).1) heL (h2 n (le_shift hn).2)

include F h10 in
theorem sconv_div {x y : Nat → R} {L M c : R} (hc : PosE K P c) (hcL : le K P c L)
    (hx : SConv K P (kSp K P) x L) (hy : SConv K P (kSp K P) y M) :
    SConv K P (kSp K P) (fun n => K.mul (y n) (F.inv (x n))) (K.mul M (F.inv L)) :=
  sconv_mul K P F h10 hy (sconv_inv K P F hc hcL hx)

end LibSConvRecip

#print axioms LibSConvRecip.posE_mul
#print axioms LibSConvRecip.eventually_ge
#print axioms LibSConvRecip.sconv_inv
#print axioms LibSConvRecip.sconv_div
