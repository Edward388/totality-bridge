/-
  lib/SConvField.lean — T46 shared library: limits of sequences in an ordered field (SeqCont.SConv in kSp), 1 ≠ 0.
    sconv_add, sconv_neg, sconv_sub     limits of sums, negatives and differences
    sconv_mul                           x_n → L, y_n → M ⇒ x_n y_n → L M
    sconv_smul                          c x_n → c L
    sconv_squeeze                       x_n ≤ y_n ≤ z_n, x_n → L, z_n → L ⇒ y_n → L
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxMulCont
import lib.CRealLimMul

namespace LibSConvField
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem le_shift {N1 N2 n : Nat} (h : N1 + N2 ≤ n) : N1 ≤ n ∧ N2 ≤ n :=
  ⟨Nat.le_trans (Nat.le_add_right N1 N2) h, Nat.le_trans (Nat.le_add_left N2 N1) h⟩

include F in
theorem sconv_add {x y : Nat → R} {L M : R} (hx : SConv K P (kSp K P) x L) (hy : SConv K P (kSp K P) y M) :
    SConv K P (kSp K P) (fun n => K.add (x n) (y n)) (K.add L M) := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hx _ hh
  obtain ⟨N2, h2⟩ := hy _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have c := close_add K P (h1 n (le_shift hn).1) (h2 n (le_shift hn).2)
  rw [half_add K P F he] at c
  exact c

theorem sconv_neg {x : Nat → R} {L : R} (hx : SConv K P (kSp K P) x L) :
    SConv K P (kSp K P) (fun n => K.neg (x n)) (K.neg L) := fun e he => by
  obtain ⟨N, h⟩ := hx e he
  exact ⟨N, fun n hn => close_neg K P (h n hn)⟩

include F in
theorem sconv_sub {x y : Nat → R} {L M : R} (hx : SConv K P (kSp K P) x L) (hy : SConv K P (kSp K P) y M) :
    SConv K P (kSp K P) (fun n => sub K (x n) (y n)) (sub K L M) :=
  sconv_add K P F hx (sconv_neg K P hy)

include F h10 in
/-- **Limit of a product.** -/
theorem sconv_mul {x y : Nat → R} {L M : R} (hx : SConv K P (kSp K P) x L) (hy : SConv K P (kSp K P) y M) :
    SConv K P (kSp K P) (fun n => K.mul (x n) (y n)) (K.mul L M) := fun e he => by
  obtain ⟨A, hA, bA⟩ := abs_bound K P F L
  obtain ⟨B, hB, bB⟩ := abs_bound K P F M
  have hS : P.nn (K.add A B) := P.nn_add _ _ hA hB
  have hS' := LibCxMulCont.bnd_pos K P F h10 hS
  have hi := F.mul_inv _ hS'.2
  let e' := K.mul e (F.inv (K.add (K.add A B) K.one))
  have ee : K.mul (K.add (K.add A B) K.one) e' = e := by
    show K.mul (K.add (K.add A B) K.one) (K.mul e (F.inv (K.add (K.add A B) K.one))) = e
    lib_lc K [hi] [e]
  have he' : PosE K P e' := ⟨P.nn_mul _ _ he.1 (LibOF.nn_inv K P F _ hS'.1 hS'.2), fun z => he.2 (by rw [← ee, z]; lib_ring)⟩
  obtain ⟨d, hd, hde, hd1⟩ := LibCRealLimMul.min_one K P F h10 he'
  obtain ⟨N1, h1⟩ := hx d hd
  obtain ⟨N2, h2⟩ := hy d hd
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have cx := close_sub K P (h1 n (le_shift hn).1)
  have cy := close_sub K P (h2 n (le_shift hn).2)
  have t1 := close_mul K P F h10 (close_mono K P hd1 cx) cy
  have t2 := close_mul K P F h10 bA cy
  have t3 := close_mul K P F h10 bB cx
  have s := close_add K P (close_add K P t1 t2) t3
  have v : K.add (K.add (K.mul (sub K (x n) L) (sub K (y n) M)) (K.mul L (sub K (y n) M))) (K.mul M (sub K (x n) L))
      = sub K (K.mul (x n) (y n)) (K.mul L M) := by unfold sub; lib_ring
  have z : K.add (K.add K.zero K.zero) K.zero = K.zero := by lib_ring
  rw [v, z] at s
  apply close_of_sub K P
  apply close_mono K P _ s
  have w : le K P (K.mul (K.add (K.add A B) K.one) d) (K.mul (K.add (K.add A B) K.one) e') := le_mul_left K P hS'.1 hde
  rw [ee] at w
  refine le_trans K P ?_ w
  have q : K.add (K.add (K.mul K.one d) (K.mul A d)) (K.mul B d) = K.mul (K.add (K.add A B) K.one) d := by lib_ring
  rw [q]; exact le_refl K P _

include F h10 in
theorem sconv_smul (c : R) {x : Nat → R} {L : R} (hx : SConv K P (kSp K P) x L) :
    SConv K P (kSp K P) (fun n => K.mul c (x n)) (K.mul c L) :=
  sconv_mul K P F h10 (sconv_const K P (kSp K P) c) hx

/-- **Squeeze.** -/
theorem sconv_squeeze {x y z : Nat → R} {L : R} (hxy : ∀ n, le K P (x n) (y n)) (hyz : ∀ n, le K P (y n) (z n))
    (hx : SConv K P (kSp K P) x L) (hz : SConv K P (kSp K P) z L) : SConv K P (kSp K P) y L := fun e he => by
  obtain ⟨N1, h1⟩ := hx e he
  obtain ⟨N2, h2⟩ := hz e he
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have cx : Close K P e (x n) L := h1 n (le_shift hn).1
  have cz : Close K P e (z n) L := h2 n (le_shift hn).2
  constructor
  · refine le_trans K P ?_ cz.1
    show P.nn (sub K (sub K (z n) L) (sub K (y n) L))
    have q : sub K (sub K (z n) L) (sub K (y n) L) = sub K (z n) (y n) := by unfold sub; lib_ring
    rw [q]; exact hyz n
  · refine le_trans K P ?_ cx.2
    show P.nn (sub K (sub K L (x n)) (sub K L (y n)))
    have q : sub K (sub K L (x n)) (sub K L (y n)) = sub K (y n) (x n) := by unfold sub; lib_ring
    rw [q]; exact hxy n

end LibSConvField

#print axioms LibSConvField.le_shift
#print axioms LibSConvField.sconv_add
#print axioms LibSConvField.sconv_neg
#print axioms LibSConvField.sconv_sub
#print axioms LibSConvField.sconv_mul
#print axioms LibSConvField.sconv_smul
#print axioms LibSConvField.sconv_squeeze
