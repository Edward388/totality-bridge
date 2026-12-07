/-
  lib/NatSub.lean — T46 shared library, cycle 106: natural-number subtraction lemmas (axiom-free versions).

  Core's Nat.sub_add_cancel, Nat.add_sub_cancel, Nat.sub_sub, Nat.add_sub_cancel_left, Nat.mul_sub_one … rely on propext.
  The same content via the definitional equality (n+1) − (m+1) = n − m and induction:
    le_ex                b ≤ a ⇒ ∃ c, a = b + c
    add_sub_r            (a + b) − b = a
    add_sub_l            (a + b) − a = b
    sub_add              b ≤ a ⇒ (a − b) + b = a
    add_sub_of_le        b ≤ a ⇒ b + (a − b) = a
    sub_sub'             a − b − c = a − (b + c)
    sub_eq_zero          a ≤ b ⇒ a − b = 0
    mul_sub              k·(a − b) = k·a − k·b
    sub_mul              (a − b)·k = a·k − b·k
    le_sub_of_add_le     c + b ≤ a ⇒ c ≤ a − b
    add_le_of_le_sub     b ≤ a, c ≤ a − b ⇒ c + b ≤ a
    sub_lt_self'         0 < b ≤ a ⇒ a − b < a
  (agent2 HODGE "split the range at d − s (needs Nat subtraction)"; the workaround in cycle 96 because Nat.add_sub_cancel' uses propext.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi
import lib.NatLe

namespace LibNatSub

theorem le_ex {a b : Nat} (h : b ≤ a) : ∃ c, a = b + c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨c, hc⟩ := ih; exact ⟨c + 1, by rw [hc]; rfl⟩

theorem add_sub_r (a : Nat) : ∀ b, (a + b) - b = a
  | 0 => rfl
  | b + 1 => by show (a + b + 1) - (b + 1) = a; rw [Nat.succ_sub_succ]; exact add_sub_r a b

theorem add_sub_l (a b : Nat) : (a + b) - a = b := by
  rw [show a + b = b + a by lib_nat]; exact add_sub_r b a

theorem sub_add {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  obtain ⟨c, rfl⟩ := le_ex h
  rw [add_sub_l]; lib_nat

theorem add_sub_of_le {a b : Nat} (h : b ≤ a) : b + (a - b) = a := by
  rw [show b + (a - b) = (a - b) + b by lib_nat]; exact sub_add h

theorem sub_sub' (a b : Nat) : ∀ c, a - b - c = a - (b + c)
  | 0 => rfl
  | c + 1 => by
    show Nat.pred (a - b - c) = Nat.pred (a - (b + c))
    rw [sub_sub' a b c]

theorem sub_eq_zero {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  obtain ⟨c, rfl⟩ := le_ex h
  rw [← sub_sub', Nat.sub_self, Nat.zero_sub]

theorem mul_sub (k a b : Nat) : k * (a - b) = k * a - k * b := by
  cases Nat.lt_or_ge a b with
  | inl hl =>
    rw [sub_eq_zero (Nat.le_of_lt hl), sub_eq_zero (Nat.mul_le_mul_left k (Nat.le_of_lt hl))]; lib_nat
  | inr hg =>
    obtain ⟨c, rfl⟩ := le_ex hg
    rw [add_sub_l, show k * (b + c) = k * b + k * c by lib_nat, add_sub_l]

theorem sub_mul (a b k : Nat) : (a - b) * k = a * k - b * k := by
  rw [show (a - b) * k = k * (a - b) by lib_nat, mul_sub, show k * a = a * k by lib_nat, show k * b = b * k by lib_nat]

theorem le_sub_of_add_le {a b c : Nat} (h : c + b ≤ a) : c ≤ a - b := by
  obtain ⟨d, hd⟩ := le_ex h
  rw [hd, show c + b + d = (c + d) + b by lib_nat, add_sub_r]
  exact Nat.le_add_right c d

theorem add_le_of_le_sub {a b c : Nat} (hb : b ≤ a) (h : c ≤ a - b) : c + b ≤ a := by
  have := Nat.add_le_add_right h b
  rw [sub_add hb] at this; exact this

theorem sub_lt_self' {a b : Nat} (hb : 0 < b) (h : b ≤ a) : a - b < a := by
  obtain ⟨c, rfl⟩ := le_ex h
  rw [add_sub_l]
  cases b with
  | zero => exact absurd hb (Nat.lt_irrefl 0)
  | succ b => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (by
      show c + 1 ≤ b + 1 + c
      rw [show b + 1 + c = (c + 1) + b by lib_nat]; exact Nat.le_add_right _ _)

end LibNatSub

#print axioms LibNatSub.le_ex
#print axioms LibNatSub.add_sub_r
#print axioms LibNatSub.sub_add
#print axioms LibNatSub.sub_sub'
#print axioms LibNatSub.sub_eq_zero
#print axioms LibNatSub.mul_sub
#print axioms LibNatSub.le_sub_of_add_le
#print axioms LibNatSub.sub_lt_self'
