/-
  lib/Topo.lean — T46 shared library: topological spaces in Lean 4 core without propext, choice or excluded middle.
  Sets are predicates α → Prop; a topology must respect pointwise ↔ (congr), unions are indexed by any Type.
    Topo α                  IsOpen, univ, inter, sUnion, congr
    open_empty              ∅ is open (union over Empty)
    open_const              (fun _ => p) is open for any proposition p (union over the subtype of Unit cut out by p; no excluded middle)
    open_local              U is open iff every point of U has an open neighbourhood inside U
    Cont, cont_id, cont_comp, cont_const
    induced f T             the coarsest topology making f continuous (opens = preimages, no choice needed), cont_induced
    prod T₁ T₂              the product topology (boxes), cont_fst, cont_snd, cont_pair
    discrete                every set open; cont_of_discrete
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibTopo

/-- A topology on α. -/
structure Topo (α : Type) where
  IsOpen : (α → Prop) → Prop
  univ : IsOpen (fun _ => True)
  inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  sUnion : ∀ (ι : Type) (U : ι → α → Prop), (∀ i, IsOpen (U i)) → IsOpen (fun x => ∃ i, U i x)
  congr : ∀ U V, (∀ x, U x ↔ V x) → IsOpen U → IsOpen V

variable {α β γ : Type}

theorem open_empty (T : Topo α) : T.IsOpen (fun _ => False) :=
  T.congr _ _ (fun _ => ⟨(fun ⟨i, _⟩ => nomatch i), (fun h => nomatch h)⟩)
    (T.sUnion Empty (fun _ _ => True) (fun i => nomatch i))

/-- Constant sets are open, for any proposition (no excluded middle). -/
theorem open_const (T : Topo α) (p : Prop) : T.IsOpen (fun _ => p) :=
  T.congr _ _ (fun _ => ⟨fun ⟨i, _⟩ => i.2, fun h => ⟨⟨(), h⟩, trivial⟩⟩)
    (T.sUnion (Subtype (fun _ : Unit => p)) (fun _ _ => True) (fun _ => T.univ))

/-- **Local criterion**: U is open iff each of its points has an open neighbourhood inside U. -/
theorem open_local (T : Topo α) (U : α → Prop) :
    T.IsOpen U ↔ ∀ x, U x → ∃ V, T.IsOpen V ∧ V x ∧ ∀ y, V y → U y := by
  refine ⟨fun h x hx => ⟨U, h, hx, fun _ hy => hy⟩, fun h => ?_⟩
  let ι := {V : α → Prop // T.IsOpen V ∧ ∀ y, V y → U y}
  refine T.congr _ _ (fun x => ⟨fun ⟨i, hi⟩ => i.2.2 x hi, fun hx => ?_⟩) (T.sUnion ι (fun i => i.1) (fun i => i.2.1))
  obtain ⟨V, hV, hVx, hVU⟩ := h x hx
  exact ⟨⟨V, hV, hVU⟩, hVx⟩

/-- Continuity: preimages of open sets are open. -/
def Cont (T₁ : Topo α) (T₂ : Topo β) (f : α → β) : Prop := ∀ V, T₂.IsOpen V → T₁.IsOpen (fun x => V (f x))

theorem cont_id (T : Topo α) : Cont T T (fun x => x) := fun _ h => h

theorem cont_comp (T₁ : Topo α) (T₂ : Topo β) (T₃ : Topo γ) (f : α → β) (g : β → γ)
    (hf : Cont T₁ T₂ f) (hg : Cont T₂ T₃ g) : Cont T₁ T₃ (fun x => g (f x)) :=
  fun W hW => hf _ (hg W hW)

theorem cont_const (T₁ : Topo α) (T₂ : Topo β) (c : β) : Cont T₁ T₂ (fun _ => c) :=
  fun V _ => open_const T₁ (V c)

/-! ## Induced topology -/

/-- The topology induced by f : α → β: the opens are the preimages of opens. -/
def induced (f : α → β) (T : Topo β) : Topo α where
  IsOpen U := ∃ V, T.IsOpen V ∧ ∀ x, U x ↔ V (f x)
  univ := ⟨fun _ => True, T.univ, fun _ => Iff.rfl⟩
  inter U U' := fun ⟨V, hV, e⟩ ⟨V', hV', e'⟩ =>
    ⟨fun b => V b ∧ V' b, T.inter _ _ hV hV', fun x =>
      ⟨fun ⟨a, b⟩ => ⟨(e x).1 a, (e' x).1 b⟩, fun ⟨a, b⟩ => ⟨(e x).2 a, (e' x).2 b⟩⟩⟩
  sUnion ι U hU := by
    let J := {V : β → Prop // T.IsOpen V ∧ ∀ y, V (f y) → ∃ i, U i y}
    refine ⟨fun b => ∃ j : J, j.1 b, T.sUnion J (fun j => j.1) (fun j => j.2.1), fun x => ⟨?_, ?_⟩⟩
    · intro ⟨i, hi⟩
      obtain ⟨V, hV, e⟩ := hU i
      exact ⟨⟨V, hV, fun y hy => ⟨i, (e y).2 hy⟩⟩, (e x).1 hi⟩
    · intro ⟨j, hj⟩
      exact j.2.2 x hj
  congr U U' h := fun ⟨V, hV, e⟩ => ⟨V, hV, fun x => ⟨fun hx => (e x).1 ((h x).2 hx), fun hx => (h x).1 ((e x).2 hx)⟩⟩

theorem cont_induced (f : α → β) (T : Topo β) : Cont (induced f T) T f := fun V hV => ⟨V, hV, fun _ => Iff.rfl⟩

/-- A map into an induced topology is continuous iff its composite is. -/
theorem cont_into_induced (T₀ : Topo γ) (f : α → β) (T : Topo β) (g : γ → α) (h : Cont T₀ T (fun z => f (g z))) :
    Cont T₀ (induced f T) g := fun _ ⟨V, hV, e⟩ =>
  T₀.congr _ _ (fun z => (e (g z)).symm) (h V hV)

/-! ## Product topology -/

/-- The product topology: W is open iff every point of W lies in an open box inside W. -/
def prod (T₁ : Topo α) (T₂ : Topo β) : Topo (α × β) where
  IsOpen W := ∀ p, W p → ∃ U V, T₁.IsOpen U ∧ T₂.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ q : α × β, U q.1 → V q.2 → W q
  univ := fun _ _ => ⟨fun _ => True, fun _ => True, T₁.univ, T₂.univ, trivial, trivial, fun _ _ _ => trivial⟩
  inter W W' hW hW' := fun p ⟨a, b⟩ => by
    obtain ⟨U, V, hU, hV, u, v, s⟩ := hW p a
    obtain ⟨U', V', hU', hV', u', v', s'⟩ := hW' p b
    exact ⟨fun x => U x ∧ U' x, fun y => V y ∧ V' y, T₁.inter _ _ hU hU', T₂.inter _ _ hV hV', ⟨u, u'⟩, ⟨v, v'⟩,
      fun q ⟨q1, q1'⟩ ⟨q2, q2'⟩ => ⟨s q q1 q2, s' q q1' q2'⟩⟩
  sUnion ι W hW := fun p ⟨i, hi⟩ => by
    obtain ⟨U, V, hU, hV, u, v, s⟩ := hW i p hi
    exact ⟨U, V, hU, hV, u, v, fun q a b => ⟨i, s q a b⟩⟩
  congr W W' h hW := fun p hp => by
    obtain ⟨U, V, hU, hV, u, v, s⟩ := hW p ((h p).2 hp)
    exact ⟨U, V, hU, hV, u, v, fun q a b => (h q).1 (s q a b)⟩

theorem cont_fst (T₁ : Topo α) (T₂ : Topo β) : Cont (prod T₁ T₂) T₁ (fun p => p.1) :=
  fun U hU _ hp => ⟨U, fun _ => True, hU, T₂.univ, hp, trivial, fun _ a _ => a⟩

theorem cont_snd (T₁ : Topo α) (T₂ : Topo β) : Cont (prod T₁ T₂) T₂ (fun p => p.2) :=
  fun V hV _ hp => ⟨fun _ => True, V, T₁.univ, hV, trivial, hp, fun _ _ b => b⟩

/-- **Pairing is continuous**: f, g continuous ⇒ z ↦ (f z, g z) continuous. -/
theorem cont_pair (T₀ : Topo γ) (T₁ : Topo α) (T₂ : Topo β) (f : γ → α) (g : γ → β)
    (hf : Cont T₀ T₁ f) (hg : Cont T₀ T₂ g) : Cont T₀ (prod T₁ T₂) (fun z => (f z, g z)) := fun W hW => by
  apply (open_local T₀ _).2
  intro z hz
  obtain ⟨U, V, hU, hV, u, v, s⟩ := hW (f z, g z) hz
  exact ⟨fun y => U (f y) ∧ V (g y), T₀.inter _ _ (hf U hU) (hg V hV), ⟨u, v⟩, fun y ⟨a, b⟩ => s (f y, g y) a b⟩

/-! ## Discrete topology -/

def discrete (α : Type) : Topo α where
  IsOpen _ := True
  univ := trivial
  inter _ _ _ _ := trivial
  sUnion _ _ _ := trivial
  congr _ _ _ _ := trivial

theorem cont_of_discrete (T : Topo β) (f : α → β) : Cont (discrete α) T f := fun _ _ => trivial

end LibTopo

#print axioms LibTopo.open_empty
#print axioms LibTopo.open_const
#print axioms LibTopo.open_local
#print axioms LibTopo.cont_id
#print axioms LibTopo.cont_comp
#print axioms LibTopo.cont_const
#print axioms LibTopo.cont_induced
#print axioms LibTopo.cont_into_induced
#print axioms LibTopo.cont_fst
#print axioms LibTopo.cont_snd
#print axioms LibTopo.cont_pair
#print axioms LibTopo.cont_of_discrete
#print axioms LibTopo.induced
#print axioms LibTopo.prod
