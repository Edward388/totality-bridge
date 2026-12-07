/-
  lib/NatLe.lean — T46 shared library, cycle 67: natural-number inequality tactic `lib_nat_le`.

  Since core omega and many Nat.le lemmas use propext, natural-number inequalities a ≤ b used to be chained by hand.
      lib_nat_le
  takes a ≤ b (+, ·, numerals, x ^ numeral; everything else atomic), compares normal forms (lib_nat monomial lists), and if every monomial of a occurs in b
  (with multiplicity), builds c from the remaining monomials, proves b = a + c with lib_nat, and closes with a ≤ a + c. (Inequalities needing negative coefficients are out of reach.)
    le_of_eq_add       b = a + c ⇒ a ≤ b

  Lean 4 core only (the tactic uses `import Lean`), no axioms.
-/
import lib.Semi
import lib.Gcd

namespace LibNatLe
open LibSemi

theorem le_of_eq_add {a b c : Nat} (h : b = a + c) : a ≤ b := by
  rw [h]; exact LibGcd.le_add' a c

namespace Tac
open Lean Meta Elab Tactic

/-- Multiset difference b − a of sorted monomial lists (none unless a ⊆ b). -/
partial def diffP : P → P → Option P
  | [], b => some b
  | _ :: _, [] => none
  | x :: a, y :: b =>
    if x == y then diffP a b
    else if leL y x then (diffP (x :: a) b).map (y :: ·)
    else none

def monoExpr (atoms : Array Expr) (m : List Nat) : Expr :=
  match m with
  | [] => mkNatLit 1
  | i :: rest => rest.foldl (fun acc j => mkApp2 (mkConst ``Nat.mul) acc (atoms[j]!)) (atoms[i]!)

def polyExpr (atoms : Array Expr) (p : P) : Expr :=
  match p with
  | [] => mkNatLit 0
  | m :: rest => rest.foldl (fun acc q => mkApp2 (mkConst ``Nat.add) acc (monoExpr atoms q)) (monoExpr atoms m)

elab "lib_nat_le" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let (a, b) ← match t.getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => pure (a, b)
    | (``Nat.le, #[a, b]) => pure (a, b)
    | _ => throwError "lib_nat_le: goal is not of the form a ≤ b"
  let ((ea, _), as1) ← (LibSemi.Tac.reify a).run #[]
  let ((eb, _), as2) ← (LibSemi.Tac.reify b).run as1
  let some d := diffP (nf ea) (nf eb) | throwError "lib_nat_le: not all left-hand monomials occur on the right"
  let c := polyExpr as2 d
  -- b = a + c via lib_nat
  let eqT ← mkEq b (mkApp2 (mkConst ``Nat.add) a c)
  let hm ← mkFreshExprSyntheticOpaqueMVar eqT
  let _ ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run hm.mvarId! (evalTactic (← `(tactic| lib_nat))))
  g.assign (← mkAppM ``le_of_eq_add #[hm])
  replaceMainGoal []

end Tac

/-! ## Tests -/

theorem ex1 (a b : Nat) : a * b ≤ (a + 1) * (b + 1) := by lib_nat_le
theorem ex2 (x y : Nat) : 2 * x * y ≤ (x + y) ^ 2 := by lib_nat_le
theorem ex3 (n : Nat) : n ≤ n * n + n + 3 := by lib_nat_le
example (f : Nat → Nat) (k : Nat) : f k + k ≤ f k + 2 * k + 1 := by lib_nat_le

/-- Rejects forms that do not hold. -/
example (a : Nat) : True := by
  have : a * a ≤ a ∨ True := by
    fail_if_success (apply Or.inl; lib_nat_le)
    exact Or.inr trivial
  trivial

end LibNatLe

#print axioms LibNatLe.le_of_eq_add
#print axioms LibNatLe.ex1
#print axioms LibNatLe.ex2
#print axioms LibNatLe.ex3
