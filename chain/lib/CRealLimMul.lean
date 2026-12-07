/-
  lib/CRealLimMul.lean — T46 shared library: limits of products of Cauchy reals (any ordered field (K, P, F), 1 ≠ 0).
    min_one          e > 0 ⇒ ∃ m > 0, m ≤ e, m ≤ 1   (by totality of the order)
    conv_close       X_n → L, m > 0 ⇒ for large n and large k, |(X n)_k − L_k| ≤ m
    conv_mul         X_n → L, Y_n → M ⇒ X_n Y_n → L M
    conv_mul_left    Y_n → M ⇒ c Y_n → c M
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRealLim

namespace LibCRealLimMul
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCRealLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
theorem min_one {e : R} (he : PosE K P e) : ∃ m, PosE K P m ∧ le K P m e ∧ le K P m K.one := by
  cases F.total (sub K K.one e) with
  | inl h => exact ⟨e, he, le_refl K P e, h⟩
  | inr h =>
    refine ⟨K.one, ⟨LibOF.nn_one K P, h10⟩, ?_, le_refl K P K.one⟩
    show P.nn (sub K e K.one)
    have q : sub K e K.one = K.neg (sub K K.one e) := by unfold sub; lib_ring
    rw [q]; exact h

include F in
theorem conv_close {X : Nat → CR K P} {L : CR K P} (hX : Conv K P X L) {m : R} (hm : PosE K P m) :
    ∃ N, ∀ n, N ≤ n → ∃ J, ∀ k, J ≤ k → Close K P m ((X n).1 k) (L.1 k) := by
  have hh := half_pos K P F hm
  obtain ⟨N, hN⟩ := hX (half K P F m) hh
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨J, hJ⟩ := hN n hn (half K P F m) hh
  refine ⟨J, fun k hk => ?_⟩
  have c := hJ k hk
  rw [half_add K P F hm] at c
  exact c

include h10 in
/-- **Limit of a product.** -/
theorem conv_mul {X Y : Nat → CR K P} {L M : CR K P} (hX : Conv K P X L) (hY : Conv K P Y M) :
    Conv K P (fun n => (crR K P F h10).mul (X n) (Y n)) ((crR K P F h10).mul L M) := fun e he => by
  obtain ⟨A, hA, bA⟩ := bounded K P F h10 L.2
  obtain ⟨B, hB, bB⟩ := bounded K P F h10 M.2
  have hA' : P.nn (K.add A K.one) := P.nn_add _ _ hA (LibOF.nn_one K P)
  obtain ⟨e', pe', le'⟩ := scale K P F h10 he hA' hB
  obtain ⟨m, pm, lme, lm1⟩ := min_one K P F h10 pe'
  obtain ⟨N1, h1⟩ := conv_close K P F hX pm
  obtain ⟨N2, h2⟩ := conv_close K P F hY pm
  refine ⟨N1 + N2, fun n hn δ hδ => ?_⟩
  obtain ⟨J1, j1⟩ := h1 n (le_l hn)
  obtain ⟨J2, j2⟩ := h2 n (le_r hn)
  refine ⟨J1 + J2, fun k hk => ?_⟩
  have cx := j1 k (le_l hk)
  have cy := j2 k (le_r hk)
  have bx : Close K P (K.add A K.one) ((X n).1 k) K.zero := by
    have c := close_tri K P cx (bA k)
    apply close_mono K P _ c
    have q : le K P (K.add m A) (K.add K.one A) := le_add2 K P lm1 (le_refl K P A)
    have r : K.add K.one A = K.add A K.one := by lib_ring
    rw [r] at q; exact q
  have p := close_prod K P F h10 bx (bB k) (close_mono K P lme cx) (close_mono K P lme cy)
  exact close_mono K P (le_trans K P le' (le_add_pos K P e hδ.1)) p

include h10 in
theorem conv_mul_left (c : CR K P) {Y : Nat → CR K P} {M : CR K P} (hY : Conv K P Y M) :
    Conv K P (fun n => (crR K P F h10).mul c (Y n)) ((crR K P F h10).mul c M) :=
  conv_mul K P F h10 (conv_const K P c) hY

end LibCRealLimMul

#print axioms LibCRealLimMul.min_one
#print axioms LibCRealLimMul.conv_close
#print axioms LibCRealLimMul.conv_mul
#print axioms LibCRealLimMul.conv_mul_left
