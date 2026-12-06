/-
  lib/CReal.lean — T46 shared library, cycle 78: Cauchy reals form a commutative ring up to ≈ (seventh step toward the reals).

    SRing T                  equivalence relation eqv with operations, congruence (add/mul/neg respect eqv), the 8 laws up to eqv
    CR K P                   Cauchy sequences {s // Cauchy s}
    eqv_of_pt                pointwise equal ⇒ ≈ (funext is not used: funext is a theorem derived from Quot.sound)
    crR h10 : SRing (CR K P) Cauchy reals over an ordered field (K, P, F) with 1 ≠ 0
    ofR                      embedding as constant sequences; ofR_add, ofR_mul (≈)
  (agent3's CComplete is a structure over K using `=` and DecidableEq, so the reals cannot be a model of it without axioms: see INDEX "request status".)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchyMul

namespace LibCReal
open DetChain LibRing LibCS LibGron LibCauchy

/-- Commutative ring up to an equivalence relation. -/
structure SRing (T : Type) where
  eqv : T → T → Prop
  add : T → T → T
  mul : T → T → T
  neg : T → T
  zero : T
  one : T
  refl : ∀ x, eqv x x
  symm : ∀ {x y}, eqv x y → eqv y x
  trans : ∀ {x y z}, eqv x y → eqv y z → eqv x z
  add_congr : ∀ {x x' y y'}, eqv x x' → eqv y y' → eqv (add x y) (add x' y')
  mul_congr : ∀ {x x' y y'}, eqv x x' → eqv y y' → eqv (mul x y) (mul x' y')
  neg_congr : ∀ {x x'}, eqv x x' → eqv (neg x) (neg x')
  add_assoc : ∀ x y z, eqv (add (add x y) z) (add x (add y z))
  add_comm : ∀ x y, eqv (add x y) (add y x)
  zero_add : ∀ x, eqv (add zero x) x
  add_neg : ∀ x, eqv (add x (neg x)) zero
  mul_assoc : ∀ x y z, eqv (mul (mul x y) z) (mul x (mul y z))
  mul_comm : ∀ x y, eqv (mul x y) (mul y x)
  one_mul : ∀ x, eqv (mul one x) x
  distrib : ∀ x y z, eqv (mul x (add y z)) (add (mul x y) (mul x z))

/-- An `=`-based commutative ring is an SRing (eqv = Eq). -/
def ofCRing {R : Type} (K : CRing R) : SRing R where
  eqv := Eq
  add := K.add
  mul := K.mul
  neg := K.neg
  zero := K.zero
  one := K.one
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2
  add_congr h1 h2 := by rw [h1, h2]
  mul_congr h1 h2 := by rw [h1, h2]
  neg_congr h := by rw [h]
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_neg := K.add_neg
  mul_assoc := K.mul_assoc
  mul_comm := K.mul_comm
  one_mul := K.one_mul
  distrib := K.distrib

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

def CR : Type := {s : Nat → R // Cauchy K P s}

theorem eqv_of_pt {s t : Nat → R} (h : ∀ n, s n = t n) : Eqv K P s t := fun _ he =>
  ⟨0, fun n _ => by rw [h n]; exact close_refl K P he.1 _⟩

/-- **Cauchy reals.** -/
def crR (h10 : K.one ≠ K.zero) : SRing (CR K P) where
  eqv x y := Eqv K P x.1 y.1
  add x y := ⟨addS K x.1 y.1, cauchy_add K P F x.2 y.2⟩
  mul x y := ⟨mulS K x.1 y.1, cauchy_mul K P F h10 x.2 y.2⟩
  neg x := ⟨negS K x.1, cauchy_neg K P x.2⟩
  zero := ⟨constS K.zero, cauchy_const K P K.zero⟩
  one := ⟨constS K.one, cauchy_const K P K.one⟩
  refl x := eqv_refl K P x.1
  symm h := eqv_symm K P h
  trans h1 h2 := eqv_trans K P F h1 h2
  add_congr h1 h2 := eqv_add K P F h1 h2
  mul_congr {x _ _ y'} h1 h2 := eqv_mul K P F h10 x.2 y'.2 h1 h2
  neg_congr h := eqv_neg K P h
  add_assoc x y z := eqv_of_pt K P fun n => K.add_assoc (x.1 n) (y.1 n) (z.1 n)
  add_comm x y := eqv_of_pt K P fun n => K.add_comm (x.1 n) (y.1 n)
  zero_add x := eqv_of_pt K P fun n => K.zero_add (x.1 n)
  add_neg x := eqv_of_pt K P fun n => K.add_neg (x.1 n)
  mul_assoc x y z := eqv_of_pt K P fun n => K.mul_assoc (x.1 n) (y.1 n) (z.1 n)
  mul_comm x y := eqv_of_pt K P fun n => K.mul_comm (x.1 n) (y.1 n)
  one_mul x := eqv_of_pt K P fun n => K.one_mul (x.1 n)
  distrib x y z := eqv_of_pt K P fun n => K.distrib (x.1 n) (y.1 n) (z.1 n)

/-- Embedding as constant sequences. -/
def ofR (a : R) : CR K P := ⟨constS a, cauchy_const K P a⟩

theorem ofR_add (h10 : K.one ≠ K.zero) (a b : R) :
    (crR K P F h10).eqv ((crR K P F h10).add (ofR K P a) (ofR K P b)) (ofR K P (K.add a b)) :=
  eqv_of_pt K P fun _ => rfl

theorem ofR_mul (h10 : K.one ≠ K.zero) (a b : R) :
    (crR K P F h10).eqv ((crR K P F h10).mul (ofR K P a) (ofR K P b)) (ofR K P (K.mul a b)) :=
  eqv_of_pt K P fun _ => rfl

end LibCReal

theorem LibRat.one_ne_zero : LibRat.ratR.one ≠ LibRat.ratR.zero := fun h =>
  have e : Int.ofNat 1 = Int.ofNat 0 := congrArg LibRat.Q.num h
  Nat.noConfusion (Int.ofNat.inj e)

/-- Cauchy reals over ℚ. -/
def LibCReal.realQ : LibCReal.SRing (LibCReal.CR LibRat.ratR LibRat.ratPos) :=
  LibCReal.crR LibRat.ratR LibRat.ratPos LibRat.ratOF LibRat.one_ne_zero

#print axioms LibCReal.ofCRing
#print axioms LibCReal.crR
#print axioms LibCReal.ofR_mul
#print axioms LibRat.one_ne_zero
#print axioms LibCReal.realQ
