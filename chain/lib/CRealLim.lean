/-
  lib/CRealLim.lean — T46 shared library: limits of sequences of Cauchy reals (any ordered field (K, P, F), 1 ≠ 0).
    CloseR e x y           |x − y| ≤ e for reals: for every δ > 0, |x_n − y_n| ≤ e + δ for all large n
    Conv X L               X_n → L: for every e > 0, CloseR e (X n) L for all large n
    closeR_symm, closeR_tri, closeR_add, eqv_closeR (x ≈ y ⇒ CloseR 0), eqv_of_closeR (CloseR e for all e > 0 ⇒ ≈)
    conv_const, conv_seq   every real is the limit of its rational approximants: ofR (x_n) → x
    conv_unique            limits are unique up to ≈
    conv_congr             X_n → L, L ≈ L' ⇒ X_n → L'
    conv_add, conv_neg     limits of sums and negatives
    CxConv, cx_conv_add    complex limits (componentwise)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRealInv

namespace LibCRealLim
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCxReal

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def CloseR (e : R) (x y : CR K P) : Prop :=
  ∀ δ, PosE K P δ → ∃ N, ∀ n, N ≤ n → Close K P (K.add e δ) (x.1 n) (y.1 n)

def Conv (X : Nat → CR K P) (L : CR K P) : Prop :=
  ∀ e, PosE K P e → ∃ N, ∀ n, N ≤ n → CloseR K P e (X n) L

theorem i4 (a b h : R) : K.add (K.add a h) (K.add b h) = K.add (K.add a b) (K.add h h) := by lib_ring
theorem i_add0 (a : R) : K.add a K.zero = a := by lib_ring

theorem le_add_pos (e : R) {δ : R} (hδ : P.nn δ) : le K P e (K.add e δ) := by
  show P.nn (sub K (K.add e δ) e)
  have h : sub K (K.add e δ) e = δ := by unfold sub; lib_ring
  rw [h]; exact hδ

theorem closeR_symm {e : R} {x y : CR K P} (h : CloseR K P e x y) : CloseR K P e y x := fun δ hδ => by
  obtain ⟨N, hN⟩ := h δ hδ
  exact ⟨N, fun n hn => close_symm K P (hN n hn)⟩

theorem closeR_tri (G : LibOF.OF K P) {a b : R} {x y z : CR K P} (ha : CloseR K P a x y) (hb : CloseR K P b y z) :
    CloseR K P (K.add a b) x z := fun δ hδ => by
  have hh := half_pos K P G hδ
  obtain ⟨N1, h1⟩ := ha _ hh
  obtain ⟨N2, h2⟩ := hb _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have c := close_tri K P (h1 n (le_l hn)) (h2 n (le_r hn))
  rw [i4, half_add K P G hδ] at c
  exact c

theorem closeR_add {a b : R} {x y z w : CR K P} (ha : CloseR K P a x y) (hb : CloseR K P b z w) :
    CloseR K P (K.add a b) ((crR K P F h10).add x z) ((crR K P F h10).add y w) := fun δ hδ => by
  have hh := half_pos K P F hδ
  obtain ⟨N1, h1⟩ := ha _ hh
  obtain ⟨N2, h2⟩ := hb _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have c := close_add K P (h1 n (le_l hn)) (h2 n (le_r hn))
  rw [i4, half_add K P F hδ] at c
  exact c

theorem closeR_neg {a : R} {x y : CR K P} (ha : CloseR K P a x y) :
    CloseR K P a ((crR K P F h10).neg x) ((crR K P F h10).neg y) := fun δ hδ => by
  obtain ⟨N, hN⟩ := ha δ hδ
  exact ⟨N, fun n hn => close_neg K P (hN n hn)⟩

theorem eqv_closeR {x y : CR K P} (h : (crR K P F h10).eqv x y) : CloseR K P K.zero x y := fun δ hδ => by
  obtain ⟨N, hN⟩ := h δ hδ
  exact ⟨N, fun n hn => by rw [K.zero_add]; exact hN n hn⟩

theorem eqv_of_closeR {x y : CR K P} (h : ∀ e, PosE K P e → CloseR K P e x y) : (crR K P F h10).eqv x y :=
  fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N, hN⟩ := h _ hh _ hh
  exact ⟨N, fun n hn => by rw [← half_add K P F he]; exact hN n hn⟩

theorem conv_const (L : CR K P) : Conv K P (fun _ => L) L := fun _ he =>
  ⟨0, fun _ _ _ hδ => ⟨0, fun n _ => close_refl K P (P.nn_add _ _ he.1 hδ.1) (L.1 n)⟩⟩

/-- **Density**: a Cauchy real is the limit of the constant reals of its own terms. -/
theorem conv_seq (x : CR K P) : Conv K P (fun n => ofR K P (x.1 n)) x := fun e he => by
  obtain ⟨M, hM⟩ := x.2 e he
  exact ⟨M, fun n hn δ hδ => ⟨M, fun k hk => close_mono K P (le_add_pos K P e hδ.1) (hM n k hn hk)⟩⟩

theorem conv_unique {X : Nat → CR K P} {L M : CR K P} (hL : Conv K P X L) (hM : Conv K P X M) :
    (crR K P F h10).eqv L M := by
  apply eqv_of_closeR K P F h10
  intro e he
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hL _ hh
  obtain ⟨N2, h2⟩ := hM _ hh
  have c := closeR_tri K P F (closeR_symm K P (h1 (N1 + N2) (le_l (Nat.le_refl _)))) (h2 (N1 + N2) (le_r (Nat.le_refl _)))
  rw [half_add K P F he] at c
  exact c

theorem conv_congr {X : Nat → CR K P} {L L' : CR K P} (hX : Conv K P X L) (hL : (crR K P F h10).eqv L L') :
    Conv K P X L' := fun e he => by
  obtain ⟨N, hN⟩ := hX e he
  refine ⟨N, fun n hn => ?_⟩
  have c := closeR_tri K P F (hN n hn) (eqv_closeR K P F h10 hL)
  rw [i_add0] at c
  exact c

theorem conv_add {X Y : Nat → CR K P} {L M : CR K P} (hX : Conv K P X L) (hY : Conv K P Y M) :
    Conv K P (fun n => (crR K P F h10).add (X n) (Y n)) ((crR K P F h10).add L M) := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hX _ hh
  obtain ⟨N2, h2⟩ := hY _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have c := closeR_add K P F h10 (h1 n (le_l hn)) (h2 n (le_r hn))
  rw [half_add K P F he] at c
  exact c

theorem conv_neg {X : Nat → CR K P} {L : CR K P} (hX : Conv K P X L) :
    Conv K P (fun n => (crR K P F h10).neg (X n)) ((crR K P F h10).neg L) := fun e he => by
  obtain ⟨N, hN⟩ := hX e he
  exact ⟨N, fun n hn => closeR_neg K P F h10 (hN n hn)⟩

/-- complex limits, componentwise. -/
def CxConv (Z : Nat → Cx K P) (W : Cx K P) : Prop :=
  Conv K P (fun n => (Z n).1) W.1 ∧ Conv K P (fun n => (Z n).2) W.2

theorem cx_conv_add {Z Z' : Nat → Cx K P} {W W' : Cx K P} (h : CxConv K P Z W) (h' : CxConv K P Z' W') :
    CxConv K P (fun n => (cxR K P F h10).add (Z n) (Z' n)) ((cxR K P F h10).add W W') :=
  ⟨conv_add K P F h10 h.1 h'.1, conv_add K P F h10 h.2 h'.2⟩

theorem cx_conv_unique {Z : Nat → Cx K P} {W W' : Cx K P} (h : CxConv K P Z W) (h' : CxConv K P Z W') :
    (cxR K P F h10).eqv W W' :=
  ⟨conv_unique K P F h10 h.1 h'.1, conv_unique K P F h10 h.2 h'.2⟩

end LibCRealLim

#print axioms LibCRealLim.le_add_pos
#print axioms LibCRealLim.closeR_symm
#print axioms LibCRealLim.closeR_tri
#print axioms LibCRealLim.closeR_add
#print axioms LibCRealLim.closeR_neg
#print axioms LibCRealLim.eqv_closeR
#print axioms LibCRealLim.eqv_of_closeR
#print axioms LibCRealLim.conv_const
#print axioms LibCRealLim.conv_seq
#print axioms LibCRealLim.conv_unique
#print axioms LibCRealLim.conv_congr
#print axioms LibCRealLim.conv_add
#print axioms LibCRealLim.conv_neg
#print axioms LibCRealLim.cx_conv_add
#print axioms LibCRealLim.cx_conv_unique
