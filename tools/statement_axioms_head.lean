/-
  tools/statement_axioms_head.lean — head of the file that tools/status.py generates to split the
  bridged theorems by the source of their axioms. `#statement_axioms T` prints the axioms used by
  the constants of T's statement (its type: Mathlib's ℚ, ℝ, ℂ, their constructions and instances,
  the Bridge maps), independently of T's proof, and for each such constant its module.
-/
import Bridge.Complex
import Bridge.NatInt
import Bridge.Principles
import Bridge.Rat
import Bridge.Real
import Bridge.Transfer
import Lean
open Lean Elab Command

elab "#statement_axioms " id:ident : command => do
  let n := id.getId
  let env ← getEnv
  let some ci := env.find? n | throwError "unknown {n}"
  let mut s : NameSet := {}
  let mut srcs : Array String := #[]
  for c in ci.type.getUsedConstants do
    let ax ← collectAxioms c
    for a in ax do s := s.insert a
    if ax.size > 0 then
      let mod := match env.getModuleIdxFor? c with
        | some i => env.header.moduleNames[i.toNat]!.toString
        | none => "?"
      srcs := srcs.push s!"{c}@{mod}"
  let l := (s.toList.map toString).toArray.qsort (· < ·)
  logInfo m!"statement-axioms {n}: [{", ".intercalate l.toList}] from [{", ".intercalate srcs.toList}]"
