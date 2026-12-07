/-
  lib/NatGcdCore.lean — T46 shared library: Lean core's `Nat.gcd` without axioms.
  Core's own lemmas about `Nat.gcd` (even `Nat.gcd.eq_def`) depend on Quot.sound / propext, because
  `Nat.gcd` is defined by well-founded recursion. It is compiled to the fuel recursion
  `WellFounded.Nat.fix.go`, so induction on the fuel identifies it with the chain's Euclid `LibGcdF.gcdF`.
    go_gcdF          the fuel recursion of Nat.gcd equals gcdF (fuel, arguments swapped)
    eager_gt         m < WellFounded.Nat.eager (m + 1)
    gcd_eq_gcdF      Nat.gcd m n = gcdF f n m for some f > m
    gcd_dvd_left', gcd_dvd_right', dvd_gcd'     the gcd properties of core's Nat.gcd
    coprime_of_cop, cop_of_coprime              Nat.Coprime a b ↔ every common divisor is 1 (two directions)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GcdFun
import lib.NatModBridge

namespace LibNatGcdCore
open LibMod LibGcdF

/-- The step function of a fuel recursion shaped like `Nat.gcd`. -/
theorem go_gen {h : (_ : Nat) ×' Nat → Nat}
    {F : (x : (_ : Nat) ×' Nat) → ((y : (_ : Nat) ×' Nat) → InvImage (fun a b => a < b) h y x → Nat) → Nat}
    (hh : ∀ m n, h ⟨m, n⟩ = m)
    (hF0 : ∀ n g, F ⟨0, n⟩ g = n)
    (hFs : ∀ k n g p, F ⟨k + 1, n⟩ g = g ⟨n % (k + 1), k + 1⟩ p) :
    ∀ (f m n : Nat) (hf : h ⟨m, n⟩ < f), WellFounded.Nat.fix.go h F f ⟨m, n⟩ hf = gcdF f n m
  | 0, m, n, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, m, n, hf => by
    show F ⟨m, n⟩ (fun y hy => WellFounded.Nat.fix.go h F f y _) = gcdF (f + 1) n m
    cases m with
    | zero => rw [hF0]; rfl
    | succ k =>
      have hk : k + 1 < f + 1 := hh (k + 1) n ▸ hf
      have hm : 0 < k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hr : n % (k + 1) < k + 1 := (LibNatMod.mod_eq_md hm n).symm ▸ md_lt hm n
      have p : InvImage (fun a b => a < b) h ⟨n % (k + 1), k + 1⟩ ⟨k + 1, n⟩ := by
        show h ⟨n % (k + 1), k + 1⟩ < h ⟨k + 1, n⟩
        rw [hh, hh]; exact hr
      rw [hFs k n _ p]
      have hf' : h ⟨n % (k + 1), k + 1⟩ < f := by
        rw [hh]; exact Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hk)
      show WellFounded.Nat.fix.go h F f ⟨n % (k + 1), k + 1⟩ _ = gcdF f (k + 1) (md (k + 1) n)
      rw [go_gen hh hF0 hFs f (n % (k + 1)) (k + 1) hf', LibNatMod.mod_eq_md hm n]

theorem eager_gt (m : Nat) : m < WellFounded.Nat.eager (m + 1) := by
  show m < (if Nat.beq (m + 1) (m + 1) = true then m + 1 else m + 1)
  cases Nat.beq (m + 1) (m + 1) with
  | true => exact Nat.lt_succ_self m
  | false => exact Nat.lt_succ_self m

/-- **Core's `Nat.gcd` is the chain's Euclid** (with enough fuel). -/
theorem gcd_eq_gcdF (m n : Nat) : ∃ f, m < f ∧ Nat.gcd m n = gcdF f n m := by
  refine ⟨WellFounded.Nat.eager (m + 1), eager_gt m, ?_⟩
  delta Nat.gcd Nat.gcd._unary WellFounded.Nat.fix
  exact go_gen (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) _ m n _

theorem gcd_spec' (m n : Nat) :
    (Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n) ∧ (∀ d, d ∣ m → d ∣ n → d ∣ Nat.gcd m n) := by
  obtain ⟨f, hf, e⟩ := gcd_eq_gcdF m n
  have s := gcdF_spec f n m hf
  rw [e]
  exact ⟨⟨s.1.2, s.1.1⟩, fun d hm hn => s.2 d hn hm⟩

theorem gcd_dvd_left' (m n : Nat) : Nat.gcd m n ∣ m := (gcd_spec' m n).1.1
theorem gcd_dvd_right' (m n : Nat) : Nat.gcd m n ∣ n := (gcd_spec' m n).1.2
theorem dvd_gcd' {m n d : Nat} (hm : d ∣ m) (hn : d ∣ n) : d ∣ Nat.gcd m n := (gcd_spec' m n).2 d hm hn

/-- Every common divisor 1 ⇒ `Nat.Coprime`. -/
theorem coprime_of_cop {a b : Nat} (h : ∀ e, e ∣ a → e ∣ b → e = 1) : Nat.Coprime a b :=
  h (Nat.gcd a b) (gcd_dvd_left' a b) (gcd_dvd_right' a b)

/-- `Nat.Coprime` ⇒ every common divisor is 1. -/
theorem cop_of_coprime {a b : Nat} (h : Nat.Coprime a b) : ∀ e, e ∣ a → e ∣ b → e = 1 := fun e h1 h2 => by
  have t := dvd_gcd' h1 h2
  have h' : Nat.gcd a b = 1 := h
  rw [h'] at t
  exact LibGcd.dvd_one' t

end LibNatGcdCore

#print axioms LibNatGcdCore.go_gen
#print axioms LibNatGcdCore.eager_gt
#print axioms LibNatGcdCore.gcd_eq_gcdF
#print axioms LibNatGcdCore.gcd_spec'
#print axioms LibNatGcdCore.gcd_dvd_left'
#print axioms LibNatGcdCore.gcd_dvd_right'
#print axioms LibNatGcdCore.dvd_gcd'
#print axioms LibNatGcdCore.coprime_of_cop
#print axioms LibNatGcdCore.cop_of_coprime
