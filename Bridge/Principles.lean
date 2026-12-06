/-
  Bridge/Principles.lean — the hypothesis "C" of the bridged theorems.

  A theorem moved from Mathlib to the chain is stated as `Classical3 → X`: it receives, as a
  hypothesis, the logical principles that Mathlib's proofs rest on. Their sources in the chain are
  listed in AXIOM_SOURCES.md (entries AS-LEM, AS-AC, AS-PE, AS-QUOT).

  Tags (first word of every docstring):
    [native]   proved without Mathlib's proofs; `#print axioms` shows no axioms.
    [bridged]  proved through Mathlib; `#print axioms` shows propext / Classical.choice / Quot.sound.
-/

namespace Bridge

/-- The principles of the Mathlib side, as one hypothesis.
principle: AXIOM_SOURCES#AS-LEM, AXIOM_SOURCES#AS-AC, AXIOM_SOURCES#AS-PE, AXIOM_SOURCES#AS-QUOT -/
structure Classical3 : Prop where
  lem : ∀ p : Prop, p ∨ ¬ p
  ac : ∀ (α : Type) (β : α → Type), (∀ a, Nonempty (β a)) → Nonempty (∀ a, β a)
  pe : ∀ p q : Prop, (p ↔ q) → p = q
  quot : ∀ (α : Type) (r : α → α → Prop) (a b : α), r a b → Quot.mk r a = Quot.mk r b

/-- [bridged] Lean's built-in axioms give `Classical3` (the classical track). -/
theorem classical3 : Classical3 where
  lem := Classical.em
  ac _ _ h := ⟨fun a => Classical.choice (h a)⟩
  pe _ _ h := propext h
  quot _ _ _ _ h := Quot.sound h

end Bridge

#print axioms Bridge.classical3
