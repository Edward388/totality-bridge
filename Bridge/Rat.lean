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
import lib.RatCmp
import lib.IntOrder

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

/-! ### The order, by hand (no core `Int` order lemmas: they use propext) -/

/-- z ≥ 0 in the chain's form. -/
def Pz (z : ℤ) : Prop := ∃ n, z = Int.ofNat n

/-- [native] Two nonnegative integers cannot sum to −1. -/
theorem pz_contra {a b : ℤ} (ha : Pz a) (hb : Pz b) (e : a + b + 1 = 0) : False := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  have e' : Int.ofNat (m + n + 1) = 0 := by
    show Int.ofNat m + Int.ofNat n + 1 = 0
    rw [← hm, ← hn]; exact e
  exact Int.noConfusion e' (fun h => Nat.noConfusion h)

/-- [native] Two nonnegative integers summing to 0: the second is 0. -/
theorem pz_sum_zero {a b : ℤ} (ha : Pz a) (hb : Pz b) (e : a + b = 0) : b = 0 := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  cases n with
  | zero => exact hn
  | succ n =>
    have e' : Int.ofNat (m + n + 1) = 0 := by
      show Int.ofNat m + Int.ofNat (n + 1) = 0
      rw [← hm, ← hn]; exact e
    exact Int.noConfusion e' (fun h => Nat.noConfusion h)

theorem pz_add {a b : ℤ} (ha : Pz a) (hb : Pz b) : Pz (a + b) := LibIntOrder.intPos.nn_add a b ha hb
theorem pz_mul {a b : ℤ} (ha : Pz a) (hb : Pz b) : Pz (a * b) := LibIntOrder.intPos.nn_mul a b ha hb
theorem pz_ofNat (n : ℕ) : Pz (Int.ofNat n) := ⟨n, rfl⟩

/-- [native] A positive denominator: d − 1 ≥ 0. -/
theorem pz_den (x : Q) : Pz (Int.ofNat x.den - 1) := by
  cases h : x.den with
  | zero => exact absurd (h ▸ x.den_pos) (Nat.lt_irrefl 0)
  | succ j => exact ⟨j, by show Int.ofNat j + 1 - 1 = Int.ofNat j; lib_int⟩

/-- [native] `decide (a ≤ b)` is the chain's b − a ≥ 0. -/
theorem dec_le_true (a b : ℤ) : decide (a ≤ b) = true ↔ Pz (b - a) :=
  ⟨fun h => have hh : a ≤ b := of_decide_eq_true h; LibIntOrder.nonneg_ofNat hh,
   fun ⟨n, hn⟩ => decide_eq_true (show a ≤ b from show Int.NonNeg (b - a) by rw [hn]; exact Int.NonNeg.mk n)⟩

/-- [native] `decide (a < b)` is the chain's b − (a + 1) ≥ 0. -/
theorem dec_lt_true (a b : ℤ) : decide (a < b) = true ↔ Pz (b - (a + 1)) :=
  ⟨fun h => have hh : a < b := of_decide_eq_true h; LibIntOrder.nonneg_ofNat hh,
   fun ⟨n, hn⟩ => decide_eq_true (show a < b from show Int.NonNeg (b - (a + 1)) by rw [hn]; exact Int.NonNeg.mk n)⟩

/-- [native] `decide (a < b) = false` is the chain's a − b ≥ 0. -/
theorem dec_lt_false (a b : ℤ) : decide (a < b) = false ↔ Pz (a - b) := by
  constructor
  · intro h
    cases LibIntOrder.int_total (a - b) with
    | inl p => exact p
    | inr p =>
      -- b − a ≥ 0; if b − a = 0 then a − b = 0, else a < b
      obtain ⟨n, hn⟩ := p
      cases n with
      | zero =>
        have hn' : -(a - b) = 0 := hn
        exact ⟨0, by rw [show a - b = -(-(a - b)) by lib_int, hn']; rfl⟩
      | succ k =>
        have t : decide (a < b) = true := (dec_lt_true a b).2 ⟨k, by
          have hn' : -(a - b) = Int.ofNat (k + 1) := hn
          show b - (a + 1) = Int.ofNat k
          rw [show b - (a + 1) = -(a - b) - 1 by lib_int, hn']
          show Int.ofNat k + 1 - 1 = Int.ofNat k; lib_int⟩
        rw [h] at t; exact Bool.noConfusion t
  · intro p
    cases hd : decide (a < b) with
    | false => rfl
    | true =>
      exact (pz_contra p ((dec_lt_true a b).1 hd) (by lib_int)).elim

/-- [native] n·q = k·d with q ≥ 1 and k, d natural ⇒ n ≥ 0. -/
theorem pz_of_cross {n : ℤ} {q k d : ℕ} (hq : Pz (Int.ofNat q - 1))
    (c : n * Int.ofNat q = Int.ofNat k * Int.ofNat d) : Pz n := by
  cases LibIntOrder.int_total n with
  | inl p => exact p
  | inr p =>
    have p' : Pz (-n) := p
    have hz := pz_sum_zero (pz_add (pz_mul p' hq) (pz_mul (pz_ofNat k) (pz_ofNat d))) p'
      (by rw [show -n * (Int.ofNat q - 1) + Int.ofNat k * Int.ofNat d + -n = Int.ofNat k * Int.ofNat d - n * Int.ofNat q by lib_int, ← c]; lib_int)
    rw [show n = - -n by lib_int, hz]; exact ⟨0, rfl⟩

/-- [native] The chain's order on reduced fractions is cross-multiplication. -/
theorem chain_le_cross (x y : Q) :
    LibGron.le ratR ratPos x y ↔ Pz (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den) := by
  constructor
  · intro h
    have h' : NN (addQ y (negQ x)) := h
    have e : negQ x = negRaw x := (self_norm (negRaw x)).symm
    rw [e] at h'
    obtain ⟨k, hk⟩ := h'
    have c := normQ_cross (y.num * Int.ofNat x.den + -x.num * Int.ofNat y.den) (y.den * x.den)
      (mul_pos' y.den_pos x.den_pos)
    have hk' : (normQ (y.num * Int.ofNat x.den + -x.num * Int.ofNat y.den) (y.den * x.den)
      (mul_pos' y.den_pos x.den_pos)).num = Int.ofNat k := hk
    rw [hk'] at c
    have t := pz_of_cross (pz_den _) c
    rw [show y.num * Int.ofNat x.den - x.num * Int.ofNat y.den = y.num * Int.ofNat x.den + -x.num * Int.ofNat y.den by lib_int]
    exact t
  · intro p
    exact LibRatCmp.leQB_sound ((dec_le_true _ _).2 p)

/-- [native] Core's `Rat.blt (toRat y) (toRat x) = false` (that is, toRat x ≤ toRat y) is the
cross-multiplication y.num·x.den − x.num·y.den ≥ 0; each branch of `Rat.blt` by hand. -/
theorem blt_false (x y : Q) : Rat.blt (toRat y) (toRat x) = false ↔
    Pz (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den) := by
  have gen : decide (y.num * Int.ofNat x.den < x.num * Int.ofNat y.den) = false ↔
      Pz (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den) := dec_lt_false _ _
  have rest : (if y.num = 0 then decide (0 < x.num)
      else if (decide (0 < y.num) && decide (x.num ≤ 0)) = true then false
      else decide (y.num * Int.ofNat x.den < x.num * Int.ofNat y.den)) = false ↔
      Pz (y.num * Int.ofNat x.den - x.num * Int.ofNat y.den) := by
    cases hz : Int.instDecidableEq y.num 0 with
    | isTrue h =>
      show decide (0 < x.num) = false ↔ _
      have eD : y.num * Int.ofNat x.den - x.num * Int.ofNat y.den = (0 - x.num) * Int.ofNat y.den := by
        rw [h]; lib_int
      rw [eD]
      refine (dec_lt_false 0 x.num).trans ⟨fun p => pz_mul p (pz_ofNat _), fun p => ?_⟩
      cases LibIntOrder.int_total x.num with
      | inr q =>
        have q' : Pz (-x.num) := q
        rw [show (0 : ℤ) - x.num = -x.num by lib_int]; exact q'
      | inl q =>
        have hx0 := pz_sum_zero (pz_add (pz_mul q (pz_den y)) p) q (by lib_int)
        rw [hx0]; exact ⟨0, rfl⟩
    | isFalse _ =>
      show (if (decide (0 < y.num) && decide (x.num ≤ 0)) = true then false
        else decide (y.num * Int.ofNat x.den < x.num * Int.ofNat y.den)) = false ↔ _
      cases h3 : decide (0 < y.num) with
      | false => exact gen
      | true =>
        cases h4 : decide (x.num ≤ 0) with
        | false => exact gen
        | true =>
          refine ⟨fun _ => ?_, fun _ => rfl⟩
          have A := (dec_lt_true 0 y.num).1 h3
          have B := (dec_le_true x.num 0).1 h4
          rw [show y.num * Int.ofNat x.den - x.num * Int.ofNat y.den =
            (y.num - (0 + 1)) * Int.ofNat x.den + Int.ofNat x.den + (0 - x.num) * Int.ofNat y.den by lib_int]
          exact pz_add (pz_add (pz_mul A (pz_ofNat _)) (pz_ofNat _)) (pz_mul B (pz_ofNat _))
  show (if (decide (y.num < 0) && decide (0 ≤ x.num)) = true then true
      else if y.num = 0 then decide (0 < x.num)
      else if (decide (0 < y.num) && decide (x.num ≤ 0)) = true then false
      else decide (y.num * Int.ofNat x.den < x.num * Int.ofNat y.den)) = false ↔ _
  cases h1 : decide (y.num < 0) with
  | false => exact rest
  | true =>
    cases h2 : decide (0 ≤ x.num) with
    | false => exact rest
    | true =>
      refine ⟨fun h => Bool.noConfusion h, fun p => ?_⟩
      have A := (dec_lt_true y.num 0).1 h1
      have B := (dec_le_true 0 x.num).1 h2
      exact (pz_contra (pz_add (pz_add p (pz_mul A (pz_ofNat x.den))) (pz_mul B (pz_ofNat y.den))) (pz_den x)
        (by lib_int)).elim

/-- [native] The chain's order on rationals is the order on ℚ: both are the cross-multiplication
test (`chain_le_cross`, `blt_false`). (Formerly bridged: the proof went through `nn_iff`,
`toRat_add`, `sub_nonneg`.) -/
theorem le_iff (x y : Q) : LibGron.le ratR ratPos x y ↔ toRat x ≤ toRat y :=
  (chain_le_cross x y).trans (blt_false x y).symm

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
#print axioms Bridge.pz_contra
#print axioms Bridge.pz_sum_zero
#print axioms Bridge.pz_den
#print axioms Bridge.dec_le_true
#print axioms Bridge.dec_lt_true
#print axioms Bridge.dec_lt_false
#print axioms Bridge.pz_of_cross
#print axioms Bridge.chain_le_cross
#print axioms Bridge.blt_false
#print axioms Bridge.le_iff
#print axioms Bridge.toRat_injective
#print axioms Bridge.rat_corr
