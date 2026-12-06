/-
  Bridge/NatInt.lean — the chain's ℕ and ℤ are Lean core's `Nat` and `Int`, which are Mathlib's ℕ and ℤ.
  The chain's semiring `LibSemi.natS` and ring `LibInt.intR` have Mathlib's operations, by `rfl`.
-/
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Int
import lib.Semi
import lib.IntRing

namespace Bridge

/-- [native] The chain's semiring of naturals has Mathlib's `+`, `*`, `0`, `1` on ℕ. -/
theorem natS_eq (a b : ℕ) :
    LibSemi.natS.add a b = a + b ∧ LibSemi.natS.mul a b = a * b ∧
    LibSemi.natS.zero = (0 : ℕ) ∧ LibSemi.natS.one = (1 : ℕ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- [native] The chain's ring of integers has Mathlib's `+`, `*`, `-`, `0`, `1` on ℤ. -/
theorem intR_eq (a b : ℤ) :
    LibInt.intR.add a b = a + b ∧ LibInt.intR.mul a b = a * b ∧ LibInt.intR.neg a = -a ∧
    LibInt.intR.zero = (0 : ℤ) ∧ LibInt.intR.one = (1 : ℤ) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [native] The chain's order on ℕ (core `Nat.le`) is Mathlib's order. -/
theorem nat_le_eq (a b : ℕ) : Nat.le a b = (a ≤ b) := rfl

/-- [native] The chain's order on ℤ (core `Int.le`) is Mathlib's order. -/
theorem int_le_eq (a b : ℤ) : Int.le a b = (a ≤ b) := rfl

end Bridge

#print axioms Bridge.natS_eq
#print axioms Bridge.intR_eq
#print axioms Bridge.nat_le_eq
#print axioms Bridge.int_le_eq
