/-
  lib/FastGcd.lean — T46 shared library, cycle 99: fast gcd (computed with core operations + Bool check).

    egcd               extended Euclid (core %, /; fast in the kernel)
    fgcd a b           check egcd's (g, x, y) (a = (a/g)·g, b = (b/g)·g, x a + y b = g; all Bool) — g if it passes, otherwise LibGcdF.gcd
    fgcd_dvd_left/right, dvd_fgcd, fgcd_pos       same specification as LibGcdF (proof uses only the checked values; no core division lemmas (propext))
    test: fgcd 123456789012 987654321098 = 2 by decide
  (Cycle 72 LibGcdF.gcd uses unary remainders and is slow on large numbers. Use this for fast ℚ normalization; the technique is the same as LibISqrt.mid.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GcdFun
import lib.IntRing
import lib.Order

namespace LibFastGcd
open LibInt

/-- Extended Euclid: (x, y, g), expected x·a + y·b = g. -/
def egcd : Nat → Nat → Nat → Int × Int × Nat
  | 0, a, _ => (1, 0, a)
  | f + 1, a, b =>
    cond (Nat.beq b 0) (1, 0, a)
      (let r := egcd f b (a % b)
       (r.2.1, r.1 - Int.ofNat (a / b) * r.2.1, r.2.2))

/-- Check result (Bool). -/
def ok (a b : Nat) (r : Int × Int × Nat) : Bool :=
  cond (Nat.beq a ((a / r.2.2) * r.2.2))
    (cond (Nat.beq b ((b / r.2.2) * r.2.2))
      (decide (r.1 * Int.ofNat a + r.2.1 * Int.ofNat b = Int.ofNat r.2.2)) false) false

def fgcd (a b : Nat) : Nat :=
  cond (ok a b (egcd (a + b + 1) a b)) (egcd (a + b + 1) a b).2.2 (LibGcdF.gcd a b)

/-- If the check passes, the three properties hold. -/
theorem ok_spec {a b : Nat} {r : Int × Int × Nat} (h : ok a b r = true) :
    r.2.2 ∣ a ∧ r.2.2 ∣ b ∧ r.1 * Int.ofNat a + r.2.1 * Int.ofNat b = Int.ofNat r.2.2 := by
  unfold ok at h
  cases h1 : Nat.beq a ((a / r.2.2) * r.2.2) with
  | false => rw [h1] at h; exact Bool.noConfusion h
  | true =>
    rw [h1] at h
    cases h2 : Nat.beq b ((b / r.2.2) * r.2.2) with
    | false => rw [h2] at h; exact Bool.noConfusion h
    | true =>
      rw [h2] at h
      have e1 := LibMod.beq_true h1
      have e2 := LibMod.beq_true h2
      exact ⟨⟨a / r.2.2, by rw [show r.2.2 * (a / r.2.2) = a / r.2.2 * r.2.2 by lib_nat]; exact e1⟩,
        ⟨b / r.2.2, by rw [show r.2.2 * (b / r.2.2) = b / r.2.2 * r.2.2 by lib_nat]; exact e2⟩,
        of_decide_eq_true h⟩

/-- In Bézout form, a common divisor divides g. -/
theorem dvd_of_bezout {a b g d : Nat} {x y : Int} (hb : x * Int.ofNat a + y * Int.ofNat b = Int.ofNat g)
    (ha : d ∣ a) (hbd : d ∣ b) : d ∣ g := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hbd
  apply LibGcd.idv_nat
  refine ⟨x * Int.ofNat a' + y * Int.ofNat b', ?_⟩
  rw [← hb]
  show x * Int.ofNat (d * a') + y * Int.ofNat (d * b') = Int.ofNat d * (x * Int.ofNat a' + y * Int.ofNat b')
  lib_int

theorem fgcd_spec (a b : Nat) :
    (fgcd a b ∣ a ∧ fgcd a b ∣ b) ∧ (∀ d, d ∣ a → d ∣ b → d ∣ fgcd a b) := by
  unfold fgcd
  cases h : ok a b (egcd (a + b + 1) a b) with
  | true =>
    have ⟨h1, h2, h3⟩ := ok_spec h
    exact ⟨⟨h1, h2⟩, fun d da db => dvd_of_bezout h3 da db⟩
  | false => exact LibGcdF.gcd_spec a b

theorem fgcd_dvd_left (a b : Nat) : fgcd a b ∣ a := (fgcd_spec a b).1.1
theorem fgcd_dvd_right (a b : Nat) : fgcd a b ∣ b := (fgcd_spec a b).1.2
theorem dvd_fgcd {a b d : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ fgcd a b := (fgcd_spec a b).2 d ha hb

theorem fgcd_pos {a b : Nat} (h : 0 < b) : 0 < fgcd a b := by
  cases hg : fgcd a b with
  | succ g => exact Nat.succ_le_succ (Nat.zero_le g)
  | zero =>
    have := fgcd_dvd_right a b
    rw [hg] at this
    obtain ⟨c, hc⟩ := this
    rw [hc, FTAChain.nzero_mul] at h
    exact absurd h (Nat.lt_irrefl 0)

/-- The two gcds are equal (they divide each other). -/
theorem fgcd_eq (a b : Nat) (hb : 0 < b) : fgcd a b = LibGcdF.gcd a b :=
  Nat.le_antisymm
    (LibOrd.le_of_dvd' (LibGcdF.gcd_pos hb) (LibGcdF.dvd_gcd (fgcd_dvd_left a b) (fgcd_dvd_right a b)))
    (LibOrd.le_of_dvd' (fgcd_pos hb) (dvd_fgcd (LibGcdF.gcd_dvd_left a b) (LibGcdF.gcd_dvd_right a b)))

example : fgcd 123456789012 987654321098 = 2 := by decide
example : fgcd 12 18 = 6 := by decide

end LibFastGcd

#print axioms LibFastGcd.fgcd_spec
#print axioms LibFastGcd.fgcd_pos
#print axioms LibFastGcd.fgcd_eq
