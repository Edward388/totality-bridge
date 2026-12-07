/-
  Bridge/Rat.lean — the chain's rationals `LibRat.Q` (reduced fractions, ring `ratR`, cone `ratPos`)
  and Mathlib's ℚ are the same ordered field.

    toRat, ofRat            mutually inverse maps (both are "the same reduced fraction")
    toRat_normQ             toRat (normQ n d) = n / d
    toRat_add/mul/neg/…     ring operations correspond
    nn_iff, le_iff          the chain's cone and order correspond to 0 ≤ · and ≤ on ℚ
    ratIso : Q ≃+*o ℚ       order-preserving ring isomorphism
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Hom.Ring
import lib.RatField
import lib.NatGcdCore

namespace Bridge
open LibRat

/-- [native] The chain's absolute value is `Int.natAbs`. -/
theorem absN_eq (n : ℤ) : absN n = n.natAbs := by cases n <;> rfl

/-- [native] The chain's coprimality gives `Nat.Coprime` (core's `Nat.gcd` through the chain's
Euclid, lib/NatGcdCore). (Formerly bridged: core's `Nat.gcd_dvd_left` depends on propext, Quot.sound.) -/
theorem cop_coprime {a b : ℕ} (h : Cop a b) : Nat.Coprime a b :=
  LibNatGcdCore.coprime_of_cop h

/-- [native] `Nat.Coprime` gives the chain's coprimality (lib/NatGcdCore). (Formerly bridged:
core's `Nat.dvd_gcd`, `Nat.dvd_one` depend on propext, Quot.sound.) -/
theorem coprime_cop {a b : ℕ} (h : Nat.Coprime a b) : Cop a b :=
  LibNatGcdCore.cop_of_coprime h

/-- The chain's reduced fraction as a Mathlib rational (same numerator and denominator). -/
def toRat (x : Q) : ℚ :=
  ⟨x.num, x.den, fun h => Nat.lt_irrefl 0 (h ▸ x.den_pos), (absN_eq x.num) ▸ cop_coprime x.red⟩

/-- A Mathlib rational as the chain's reduced fraction. -/
def ofRat (r : ℚ) : Q :=
  ⟨r.num, r.den, r.pos, (absN_eq r.num).symm ▸ coprime_cop r.reduced⟩

/-- [native] (Formerly bridged: `toRat`/`ofRat` carried core's propext-using `Nat.gcd` lemmas in their
proof fields; now built with lib/NatGcdCore.) -/
theorem toRat_ofRat (r : ℚ) : toRat (ofRat r) = r := rfl

/-- [native] (Formerly bridged, as `toRat_ofRat`.) -/
theorem ofRat_toRat (x : Q) : ofRat (toRat x) = x := rfl

/-- [bridged] -/
theorem toRat_eq_div (x : Q) : toRat x = (x.num : ℚ) / (x.den : ℚ) :=
  (Rat.num_div_den (toRat x)).symm

/-- [bridged] The chain's normalization is division in ℚ. -/
theorem toRat_normQ (n : ℤ) (d : ℕ) (hd : 0 < d) : toRat (normQ n d hd) = (n : ℚ) / (d : ℚ) := by
  have c := normQ_cross n d hd
  have hq := (normQ n d hd).den_pos
  rw [toRat_eq_div, div_eq_div_iff (by exact_mod_cast hq.ne') (by exact_mod_cast hd.ne')]
  have c' : ((n * ((normQ n d hd).den : ℤ) : ℤ) : ℚ) = (((normQ n d hd).num * (d : ℤ) : ℤ) : ℚ) := by
    exact congrArg (fun z : ℤ => (z : ℚ)) c
  push_cast at c'
  linarith

/-- [bridged] -/
theorem toRat_add (x y : Q) : toRat (ratR.add x y) = toRat x + toRat y := by
  show toRat (addQ x y) = _
  unfold addQ
  rw [toRat_normQ, toRat_eq_div x, toRat_eq_div y]
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  simp only [Int.ofNat_eq_natCast]
  push_cast
  field_simp

/-- [bridged] -/
theorem toRat_mul (x y : Q) : toRat (ratR.mul x y) = toRat x * toRat y := by
  show toRat (mulQ x y) = _
  unfold mulQ
  rw [toRat_normQ, toRat_eq_div x, toRat_eq_div y]
  push_cast
  rw [div_mul_div_comm]

/-- [native] |−n| = |n| for the chain's absolute value. -/
theorem absN_neg : ∀ n : ℤ, absN (-n) = absN n
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => rfl

/-- The reduced fraction (−num, den) of x, written directly. -/
def negRaw (x : Q) : Q := ⟨-x.num, x.den, x.den_pos, (absN_neg x.num).symm ▸ x.red⟩

/-- [native] Negation corresponds: the chain's `negQ x = normQ (−num) den` is the already reduced
fraction (−num, den) (`self_norm`), and core's `Rat.neg` is (−num, den). (Formerly bridged: the proof
went through `toRat_normQ`, `push_cast` and `neg_div`.) -/
theorem toRat_neg (x : Q) : toRat (ratR.neg x) = - toRat x := by
  have e : negQ x = negRaw x := (self_norm (negRaw x)).symm
  show toRat (negQ x) = Rat.neg (toRat x)
  rw [e]
  rfl

/-- [bridged] -/
theorem toRat_zero : toRat ratR.zero = 0 := by
  show toRat zeroQ = 0
  unfold zeroQ; rw [toRat_normQ]; simp

/-- [bridged] -/
theorem toRat_one : toRat ratR.one = 1 := by
  show toRat oneQ = 1
  unfold oneQ; rw [toRat_normQ]; simp

/-- [bridged] The chain's cone of nonnegative rationals is `0 ≤ ·` on ℚ. -/
theorem nn_iff (x : Q) : ratPos.nn x ↔ 0 ≤ toRat x := by
  show (∃ n, x.num = Int.ofNat n) ↔ _
  rw [← Rat.num_nonneg]
  show _ ↔ 0 ≤ x.num
  constructor
  · rintro ⟨n, hn⟩; rw [hn]; exact Int.natCast_nonneg n
  · intro h; exact ⟨x.num.toNat, (Int.toNat_of_nonneg h).symm⟩

/-- [bridged] The chain's order on rationals is Mathlib's order on ℚ. -/
theorem le_iff (x y : Q) : LibGron.le ratR ratPos x y ↔ toRat x ≤ toRat y := by
  show ratPos.nn (ratR.add y (ratR.neg x)) ↔ _
  rw [nn_iff, toRat_add, toRat_neg, ← sub_eq_add_neg, sub_nonneg]

/-- [native] (Formerly bridged, as `toRat_ofRat`.) -/
theorem toRat_injective : Function.Injective toRat := fun x y h => by
  rw [← ofRat_toRat x, h, ofRat_toRat]

instance : Add Q := ⟨ratR.add⟩
instance : Mul Q := ⟨ratR.mul⟩
instance : LE Q := ⟨LibGron.le ratR ratPos⟩

/-- The chain's ℚ and Mathlib's ℚ: an order-preserving ring isomorphism. -/
def ratIso : Q ≃+*o ℚ where
  toFun := toRat
  invFun := ofRat
  left_inv := ofRat_toRat
  right_inv := toRat_ofRat
  map_mul' := toRat_mul
  map_add' := toRat_add
  map_le_map_iff' := fun {x y} => (le_iff x y).symm

/-- [bridged] Summary: `toRat` is a bijection carrying the chain's ring operations and order to ℚ's. -/
theorem rat_corr :
    Function.Bijective toRat ∧
    (∀ x y, toRat (ratR.add x y) = toRat x + toRat y) ∧
    (∀ x y, toRat (ratR.mul x y) = toRat x * toRat y) ∧
    (∀ x, toRat (ratR.neg x) = - toRat x) ∧
    toRat ratR.zero = 0 ∧ toRat ratR.one = 1 ∧
    (∀ x y, LibGron.le ratR ratPos x y ↔ toRat x ≤ toRat y) :=
  ⟨⟨toRat_injective, fun r => ⟨ofRat r, rfl⟩⟩, toRat_add, toRat_mul, toRat_neg, toRat_zero, toRat_one, le_iff⟩

end Bridge

#print axioms Bridge.absN_eq
#print axioms Bridge.cop_coprime
#print axioms Bridge.coprime_cop
#print axioms Bridge.toRat_ofRat
#print axioms Bridge.ofRat_toRat
#print axioms Bridge.toRat_eq_div
#print axioms Bridge.toRat_normQ
#print axioms Bridge.toRat_add
#print axioms Bridge.toRat_mul
#print axioms Bridge.absN_neg
#print axioms Bridge.toRat_neg
#print axioms Bridge.toRat_zero
#print axioms Bridge.toRat_one
#print axioms Bridge.nn_iff
#print axioms Bridge.le_iff
#print axioms Bridge.toRat_injective
#print axioms Bridge.rat_corr
