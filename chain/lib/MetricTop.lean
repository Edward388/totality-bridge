/-
  lib/MetricTop.lean — T46 shared library: metric topologies with distances in an ordered field (K, P, F),
  given as closeness relations near e x y ("d(x, y) ≤ e"), so that Cauchy reals (CloseR) are an instance.
    ESp α                   near, refl, symm, tri, mono
    min2                    e, e' > 0 ⇒ ∃ m > 0, m ≤ e, m ≤ e'
    mtop S                  the metric topology: U open iff every x ∈ U has an e > 0 with near e x y ⇒ y ∈ U
    ball S x r, ball_open, ball_center, ball_near   open balls {y : d(x, y) < r}
    CtsED                   ε-δ continuity
    cont_of_ed, ed_of_cont  ε-δ continuity ↔ continuity for the metric topologies
    kSp                     the field itself (Close)
    crSp, closeR_mono, closeR_refl   the Cauchy reals (CloseR)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Topo
import lib.CRealLim

namespace LibMetricTop
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCRealLim LibTopo

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- A space with closeness relations near e x y ("d(x, y) ≤ e"). -/
structure ESp (α : Type) where
  near : R → α → α → Prop
  refl : ∀ e x, P.nn e → near e x x
  symm : ∀ e x y, near e x y → near e y x
  tri : ∀ e e' x y z, near e x y → near e' y z → near (K.add e e') x z
  mono : ∀ e e' x y, le K P e e' → near e x y → near e' x y

include F in
theorem min2 {e e' : R} (he : PosE K P e) (he' : PosE K P e') : ∃ m, PosE K P m ∧ le K P m e ∧ le K P m e' := by
  cases F.total (sub K e' e) with
  | inl h => exact ⟨e, he, le_refl K P e, h⟩
  | inr h =>
    refine ⟨e', he', ?_, le_refl K P e'⟩
    show P.nn (sub K e e')
    have q : sub K e e' = K.neg (sub K e' e) := by unfold sub; lib_ring
    rw [q]; exact h

variable {α β : Type}

/-- The metric topology. -/
def mtop (S : ESp K P α) : Topo α where
  IsOpen U := ∀ x, U x → ∃ e, PosE K P e ∧ ∀ y, S.near e x y → U y
  univ := fun _ _ => ⟨K.one, ⟨LibOF.nn_one K P, h10⟩, fun _ _ => trivial⟩
  inter U V hU hV := fun x ⟨a, b⟩ => by
    obtain ⟨e, he, hu⟩ := hU x a
    obtain ⟨e', he', hv⟩ := hV x b
    obtain ⟨m, hm, m1, m2⟩ := min2 K P F he he'
    exact ⟨m, hm, fun y hy => ⟨hu y (S.mono _ _ _ _ m1 hy), hv y (S.mono _ _ _ _ m2 hy)⟩⟩
  sUnion ι U hU := fun x ⟨i, hi⟩ => by
    obtain ⟨e, he, hu⟩ := hU i x hi
    exact ⟨e, he, fun y hy => ⟨i, hu y hy⟩⟩
  congr U V h hU := fun x hx => by
    obtain ⟨e, he, hu⟩ := hU x ((h x).2 hx)
    exact ⟨e, he, fun y hy => (h y).1 (hu y hy)⟩

/-- The open ball {y : d(x, y) < r}. -/
def ball (S : ESp K P α) (x : α) (r : R) : α → Prop := fun y => ∃ t, PosE K P t ∧ S.near (sub K r t) x y

theorem le_of_eq' {a b : R} (h : a = b) : le K P a b := by rw [h]; exact le_refl K P b

theorem ball_open (S : ESp K P α) (x : α) (r : R) : (mtop K P F h10 S).IsOpen (ball K P S x r) := fun y ⟨t, ht, hy⟩ => by
  refine ⟨half K P F t, half_pos K P F ht, fun z hz => ⟨half K P F t, half_pos K P F ht, ?_⟩⟩
  have c := S.tri _ _ _ _ _ hy hz
  apply S.mono _ _ _ _ _ c
  apply le_of_eq' K P
  have e := half_add K P F ht
  show K.add (K.add r (K.neg t)) (half K P F t) = K.add r (K.neg (half K P F t))
  lib_lc K [e] [K.one]

theorem ball_center (S : ESp K P α) (x : α) {r : R} (hr : PosE K P r) : ball K P S x r x :=
  ⟨r, hr, S.refl _ _ (by
    have q : sub K r r = K.zero := by unfold sub; lib_ring
    rw [q]; exact P.nn_zero)⟩

theorem ball_near (S : ESp K P α) (x y : α) (r : R) (h : ball K P S x r y) : S.near r x y := by
  obtain ⟨t, ht, hn⟩ := h
  apply S.mono _ _ _ _ _ hn
  show P.nn (sub K r (sub K r t))
  have q : sub K r (sub K r t) = t := by unfold sub; lib_ring
  rw [q]; exact ht.1

/-- ε-δ continuity. -/
def CtsED (S₁ : ESp K P α) (S₂ : ESp K P β) (f : α → β) : Prop :=
  ∀ x e, PosE K P e → ∃ d, PosE K P d ∧ ∀ y, S₁.near d x y → S₂.near e (f x) (f y)

theorem cont_of_ed (S₁ : ESp K P α) (S₂ : ESp K P β) (f : α → β) (h : CtsED K P S₁ S₂ f) :
    Cont (mtop K P F h10 S₁) (mtop K P F h10 S₂) f := fun V hV x hx => by
  obtain ⟨e, he, hv⟩ := hV (f x) hx
  obtain ⟨d, hd, hf⟩ := h x e he
  exact ⟨d, hd, fun y hy => hv (f y) (hf y hy)⟩

/-- **ε-δ continuity ↔ continuity** (metric topologies). -/
theorem ed_of_cont (S₁ : ESp K P α) (S₂ : ESp K P β) (f : α → β) (h : Cont (mtop K P F h10 S₁) (mtop K P F h10 S₂) f) :
    CtsED K P S₁ S₂ f := fun x e he => by
  obtain ⟨d, hd, hb⟩ := h _ (ball_open K P F h10 S₂ (f x) e) x (ball_center K P S₂ (f x) he)
  exact ⟨d, hd, fun y hy => ball_near K P S₂ (f x) (f y) e (hb y hy)⟩

/-! ## Instances -/

/-- The ordered field itself, with |a − b| ≤ e. -/
def kSp : ESp K P R where
  near e a b := Close K P e a b
  refl _ a he := close_refl K P he a
  symm _ _ _ h := close_symm K P h
  tri _ _ _ _ _ h1 h2 := close_tri K P h1 h2
  mono _ _ _ _ h c := close_mono K P h c

theorem closeR_refl {e : R} (he : P.nn e) (x : CR K P) : CloseR K P e x x := fun _ hδ =>
  ⟨0, fun n _ => close_refl K P (P.nn_add _ _ he hδ.1) (x.1 n)⟩

theorem closeR_mono {e e' : R} (h : le K P e e') {x y : CR K P} (hc : CloseR K P e x y) : CloseR K P e' x y := fun δ hδ => by
  obtain ⟨N, hN⟩ := hc δ hδ
  refine ⟨N, fun n hn => close_mono K P ?_ (hN n hn)⟩
  show P.nn (sub K (K.add e' δ) (K.add e δ))
  have q : sub K (K.add e' δ) (K.add e δ) = sub K e' e := by unfold sub; lib_ring
  rw [q]; exact h

/-- The Cauchy reals, with CloseR. -/
def crSp : ESp K P (CR K P) where
  near e x y := CloseR K P e x y
  refl _ x he := closeR_refl K P he x
  symm _ _ _ h := closeR_symm K P h
  tri _ _ _ _ _ h1 h2 := closeR_tri K P F h1 h2
  mono _ _ _ _ h c := closeR_mono K P h c

end LibMetricTop

#print axioms LibMetricTop.min2
#print axioms LibMetricTop.mtop
#print axioms LibMetricTop.le_of_eq'
#print axioms LibMetricTop.ball_open
#print axioms LibMetricTop.ball_center
#print axioms LibMetricTop.ball_near
#print axioms LibMetricTop.cont_of_ed
#print axioms LibMetricTop.ed_of_cont
#print axioms LibMetricTop.kSp
#print axioms LibMetricTop.closeR_refl
#print axioms LibMetricTop.closeR_mono
#print axioms LibMetricTop.crSp
