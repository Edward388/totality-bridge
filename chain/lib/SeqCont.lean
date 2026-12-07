/-
  lib/SeqCont.lean — T46 shared library: sequences in closeness spaces (MetricTop.ESp over an ordered field (K, P, F)).
    SConv S X x             X_n → x: for every e > 0, near e (X n) x for all large n
    sconv_const             constant sequences converge
    sconv_unique            X_n → x, X_n → y ⇒ near e x y for every e > 0
    sconv_cont              f ε-δ continuous, X_n → x ⇒ f(X_n) → f(x)
    closed_limit            C closed (complement open in mtop), X_n ∈ C, X_n → x ⇒ ¬¬ C x
    sconv_cr                for the Cauchy reals SConv crSp is CRealLim.Conv
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MetricTop

namespace LibSeqCont
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCRealLim LibMetricTop

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
variable {α β : Type}

/-- X_n → x. -/
def SConv (S : ESp K P α) (X : Nat → α) (x : α) : Prop := ∀ e, PosE K P e → ∃ N, ∀ n, N ≤ n → S.near e (X n) x

theorem sconv_const (S : ESp K P α) (x : α) : SConv K P S (fun _ => x) x := fun e he => ⟨0, fun _ _ => S.refl e x he.1⟩

include F in
/-- **Limits are unique** (up to closeness 0). -/
theorem sconv_unique (S : ESp K P α) {X : Nat → α} {x y : α} (hx : SConv K P S X x) (hy : SConv K P S X y) :
    ∀ e, PosE K P e → S.near e x y := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hx _ hh
  obtain ⟨N2, h2⟩ := hy _ hh
  have c := S.tri _ _ _ _ _ (S.symm _ _ _ (h1 (N1 + N2) (Nat.le_add_right N1 N2))) (h2 (N1 + N2) (Nat.le_add_left N2 N1))
  rw [half_add K P F he] at c
  exact c

/-- **Continuous maps preserve limits.** -/
theorem sconv_cont (S₁ : ESp K P α) (S₂ : ESp K P β) (f : α → β) (hf : CtsED K P S₁ S₂ f)
    {X : Nat → α} {x : α} (hX : SConv K P S₁ X x) : SConv K P S₂ (fun n => f (X n)) (f x) := fun e he => by
  obtain ⟨d, hd, h⟩ := hf x e he
  obtain ⟨N, hN⟩ := hX d hd
  exact ⟨N, fun n hn => S₂.symm _ _ _ (h (X n) (S₁.symm _ _ _ (hN n hn)))⟩

/-- **Closed sets contain the limits of their sequences** (constructively: not not). -/
theorem closed_limit (S : ESp K P α) (C : α → Prop) (hC : (mtop K P F h10 S).IsOpen (fun x => ¬ C x))
    {X : Nat → α} {x : α} (hX : SConv K P S X x) (hin : ∀ n, C (X n)) : ¬ ¬ C x := fun hn => by
  obtain ⟨e, he, hb⟩ := hC x hn
  obtain ⟨N, hN⟩ := hX e he
  exact hb (X N) (S.symm _ _ _ (hN N (Nat.le_refl N))) (hin N)

/-- For the Cauchy reals, SConv is CRealLim.Conv. -/
theorem sconv_cr (X : Nat → CR K P) (L : CR K P) : SConv K P (crSp K P F) X L ↔ Conv K P X L := ⟨fun h => h, fun h => h⟩

end LibSeqCont

#print axioms LibSeqCont.sconv_const
#print axioms LibSeqCont.sconv_unique
#print axioms LibSeqCont.sconv_cont
#print axioms LibSeqCont.closed_limit
#print axioms LibSeqCont.sconv_cr
