/-
  lib/RatCmp.lean — T46 shared library, cycle 102: comparison test (Bool) on ℚ and its soundness.

    leQB x y            x.num · y.den ≤ y.num · x.den  (decide on core Int ≤; fast in the kernel)
    leQB_sound          leQB x y = true ⇒ x ≤ y   (LibGron.le ratR ratPos — meshes with the ordered-field tools)
    eqQB, eqQB_sound    Bool equality of num, den ⇒ x = y
  (for checking ℚ inequalities in computational certificates (agent3 Cert*) by decide and passing them to ordered-field theorems.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FastRat
import lib.RatField

namespace LibRatCmp
open LibRat LibInt LibIntOrder

def leQB (x y : Q) : Bool := decide (x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den)

/-- **Soundness.** -/
theorem leQB_sound {x y : Q} (h : leQB x y = true) : LibGron.le ratR ratPos x y := by
  have hc : x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den := of_decide_eq_true h
  obtain ⟨k, hk⟩ := nonneg_ofNat hc
  show NN (addQ y (negQ x))
  rw [self_norm x, self_norm y, neg_n, add_nn]
  exact nn_normQ _ ⟨k, by
    rw [show y.num * Int.ofNat x.den + -x.num * Int.ofNat y.den = y.num * Int.ofNat x.den - x.num * Int.ofNat y.den by lib_int]
    exact hk⟩

def eqQB (x y : Q) : Bool := cond (decide (x.num = y.num)) (Nat.beq x.den y.den) false

theorem eqQB_sound {x y : Q} (h : eqQB x y = true) : x = y := by
  unfold eqQB at h
  cases h1 : decide (x.num = y.num) with
  | false => rw [h1] at h; exact Bool.noConfusion h
  | true =>
    rw [h1] at h
    exact Q_ext (of_decide_eq_true h1) (LibMod.beq_true h)

/-- Test: 1/3 ≤ 1/2. -/
example : LibGron.le ratR ratPos (normQ 1 3 (by decide)) (normQ 1 2 (by decide)) := leQB_sound (by decide)

end LibRatCmp

#print axioms LibRatCmp.leQB_sound
#print axioms LibRatCmp.eqQB_sound
