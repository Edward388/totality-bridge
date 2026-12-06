/-
  lib/LinComb.lean — T46 shared library, cycle 23: `lib_lc` tactic (close equalities by linear combinations of hypotheses).

  lib_ring cannot use hypotheses, so "lhs = rhs using hᵢ : aᵢ = bᵢ" had to be massaged each time with rw and auxiliary equalities.
      lib_lc K [h₁, …, hₙ] [c₁, …, cₙ]
  checks lhs − rhs = Σ cᵢ·(aᵢ − bᵢ) with lib_ring and closes the goal using each aᵢ − bᵢ = 0 (in the style of Mathlib's linear_combination).
  K : DetChain.CRing R, coefficients cᵢ are terms of R (variables or expressions). Over the integers use K := LibInt.intR; if the goal has the form `a + b`, to use
  the lib_int version first rewrite it into K.add … form with `show`.
    close, sub_zero_of        justification lemmas

  Lean 4 core only (the tactic uses `import Lean`), no axioms.
-/
import lib.RingTac

namespace LibLC
open DetChain LibRing

theorem sub_zero_of {R : Type} (K : CRing R) {a b : R} (h : a = b) : sub K a b = K.zero := by
  rw [h]; lib_ring

theorem close {R : Type} (K : CRing R) (x y s : R) (key : sub K x y = s) (hs : s = K.zero) : x = y := by
  have e : x = K.add (sub K x y) y := by lib_ring
  rw [e, key, hs, K.zero_add]

open Lean Meta Elab Tactic in
elab "lib_lc " K:term:max " [" hs:term,* "]" " [" cs:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (R, lhs, rhs) := t.eq? | throwError "lib_lc: goal is not an equality"
  let Ke ← elabTerm K none
  let hsA := hs.getElems
  let csA := cs.getElems
  unless hsA.size == csA.size do throwError "lib_lc: number of hypotheses and coefficients differ"
  -- s = Σ cᵢ · (aᵢ − bᵢ)
  let mut s : Expr ← mkAppOptM ``DetChain.CRing.zero #[R, Ke]
  for i in [0:hsA.size] do
    let hE ← elabTerm hsA[i]! none
    let hT ← zetaReduce (← instantiateMVars (← inferType hE))
    let some (_, a, b) := hT.consumeMData.eq? | throwError "lib_lc: hypothesis is not an equality"
    let c ← zetaReduce (← elabTerm csA[i]! R)
    let d ← mkAppOptM ``LibRing.sub #[R, Ke, a, b]
    let term ← mkAppOptM ``DetChain.CRing.mul #[R, Ke, c, d]
    s ← mkAppOptM ``DetChain.CRing.add #[R, Ke, s, term]
  let keyT ← mkEq (← mkAppOptM ``LibRing.sub #[R, Ke, lhs, rhs]) s
  let key ← mkFreshExprSyntheticOpaqueMVar keyT
  let _ ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run key.mvarId! (evalTactic (← `(tactic| lib_ring))))
  let zero ← mkAppOptM ``DetChain.CRing.zero #[R, Ke]
  let hsT ← mkEq s zero
  let hsM ← mkFreshExprSyntheticOpaqueMVar hsT
  -- rewrite each sub aᵢ bᵢ to 0 (expression-level rw, with reduced types), then lib_ring
  let mut goal := hsM.mvarId!
  for h in hsA do
    let hE ← elabTerm h none
    let hT ← zetaReduce (← instantiateMVars (← inferType hE))
    let some (_, a, b) := hT.consumeMData.eq? | throwError "lib_lc: hypothesis is not an equality"
    let pz ← mkAppOptM ``LibLC.sub_zero_of #[R, Ke, a, b, hE]
    let r ← goal.rewrite (← goal.getType) pz
    goal ← goal.replaceTargetEq r.eNew r.eqProof
  let _ ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run goal (evalTactic (← `(tactic| lib_ring))))
  g.assign (← mkAppOptM ``LibLC.close #[R, Ke, lhs, rhs, s, key, hsM])
  replaceMainGoal []

/-! ## Tests -/
section Tests
variable {R : Type} (K : CRing R)

/-- x = y + 1 ⇒ x² = y² + 2y + 1. -/
theorem ex1 (x y : R) (h : x = K.add y K.one) :
    K.mul x x = K.add (K.add (K.mul y y) (K.mul (castZ K 2) y)) K.one := by
  lib_lc K [h] [K.add x (K.add y K.one)]

/-- Two hypotheses: a + b = s, a b = q ⇒ a² + b² = s² − 2q. -/
theorem ex2 (a b s q : R) (h1 : K.add a b = s) (h2 : K.mul a b = q) :
    K.add (K.mul a a) (K.mul b b) = sub K (K.mul s s) (K.mul (castZ K 2) q) := by
  lib_lc K [h1, h2] [K.add (K.add a b) s, castZ K (-2)]

/-- Wrong coefficients are rejected. -/
example (x y : R) (_h : x = K.add y K.one) : True := by
  have : K.mul x x = K.mul y y ∨ True := by
    fail_if_success (apply Or.inl; lib_lc K [_h] [K.one])
    exact Or.inr trivial
  trivial

/-- Names bound by let may be mixed with their values (cycle 61). -/
example (x y : R) (h : x = K.add y K.one) : True := by
  let z := K.add y K.one
  have : K.mul x x = K.mul z z := by lib_lc K [h] [K.add x z]
  trivial

end Tests

end LibLC

#print axioms LibLC.close
#print axioms LibLC.ex1
#print axioms LibLC.ex2
