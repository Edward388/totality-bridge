/-
  lib/CxReal.lean — T46 shared library: complex numbers as pairs of Cauchy reals (C = R × R, equality ≈ in each part).
    Cx K P                 pairs of Cauchy reals over an ordered field (K, P, F)
    cxR h10 : SRing Cx     commutative ring up to ≈ (the 8 laws are pointwise ring identities)
    I, i_mul_i             i · i ≈ −1
    conj, conj_mul         complex conjugation, conj (z w) ≈ conj z · conj w, conj_add, conj_conj
    nsq, nsq_mul           |z|² = x² + y² (a Cauchy real), |zw|² ≈ |z|²|w|²
    mul_conj               z · conj z ≈ (|z|², 0)
    ofReal                 R → C, ofReal_add, ofReal_mul
    complexQ               C over the Cauchy reals of ℚ (LibCReal.realQ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CReal

namespace LibCxReal
open DetChain LibRing LibCS LibGron LibCauchy LibCReal

section Ident
variable {R : Type} (K : CRing R)

theorem ma1 (a b c d e f : R) :
    K.add (K.mul (K.add (K.mul a c) (K.neg (K.mul b d))) e) (K.neg (K.mul (K.add (K.mul a d) (K.mul b c)) f)) =
    K.add (K.mul a (K.add (K.mul c e) (K.neg (K.mul d f)))) (K.neg (K.mul b (K.add (K.mul c f) (K.mul d e)))) := by
  lib_ring

theorem ma2 (a b c d e f : R) :
    K.add (K.mul (K.add (K.mul a c) (K.neg (K.mul b d))) f) (K.mul (K.add (K.mul a d) (K.mul b c)) e) =
    K.add (K.mul a (K.add (K.mul c f) (K.mul d e))) (K.mul b (K.add (K.mul c e) (K.neg (K.mul d f)))) := by
  lib_ring

theorem mc1 (a b c d : R) :
    K.add (K.mul a c) (K.neg (K.mul b d)) = K.add (K.mul c a) (K.neg (K.mul d b)) := by lib_ring

theorem mc2 (a b c d : R) :
    K.add (K.mul a d) (K.mul b c) = K.add (K.mul c b) (K.mul d a) := by lib_ring

theorem mo1 (a b : R) : K.add (K.mul K.one a) (K.neg (K.mul K.zero b)) = a := by lib_ring

theorem mo2 (a b : R) : K.add (K.mul K.one b) (K.mul K.zero a) = b := by lib_ring

theorem md1 (a b c d e f : R) :
    K.add (K.mul a (K.add c e)) (K.neg (K.mul b (K.add d f))) =
    K.add (K.add (K.mul a c) (K.neg (K.mul b d))) (K.add (K.mul a e) (K.neg (K.mul b f))) := by lib_ring

theorem md2 (a b c d e f : R) :
    K.add (K.mul a (K.add d f)) (K.mul b (K.add c e)) =
    K.add (K.add (K.mul a d) (K.mul b c)) (K.add (K.mul a f) (K.mul b e)) := by lib_ring

theorem ii1 : K.add (K.mul K.zero K.zero) (K.neg (K.mul K.one K.one)) = K.neg K.one := by lib_ring

theorem ii2 : K.add (K.mul K.zero K.one) (K.mul K.one K.zero) = K.neg K.zero := by lib_ring

theorem cj1 (a b c d : R) :
    K.add (K.mul a c) (K.neg (K.mul b d)) = K.add (K.mul a c) (K.neg (K.mul (K.neg b) (K.neg d))) := by lib_ring

theorem cj2 (a b c d : R) :
    K.neg (K.add (K.mul a d) (K.mul b c)) = K.add (K.mul a (K.neg d)) (K.mul (K.neg b) c) := by lib_ring

theorem nm (a b c d : R) :
    K.add (K.mul (K.add (K.mul a c) (K.neg (K.mul b d))) (K.add (K.mul a c) (K.neg (K.mul b d))))
      (K.mul (K.add (K.mul a d) (K.mul b c)) (K.add (K.mul a d) (K.mul b c))) =
    K.mul (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)) := by lib_ring

theorem mj1 (a b : R) : K.add (K.mul a a) (K.neg (K.mul b (K.neg b))) = K.add (K.mul a a) (K.mul b b) := by lib_ring

theorem mj2 (a b : R) : K.add (K.mul a (K.neg b)) (K.mul b a) = K.zero := by lib_ring

theorem nn1 (a : R) : K.neg (K.neg a) = a := by lib_ring

theorem rm1 (a c : R) : K.add (K.mul a c) (K.neg (K.mul K.zero K.zero)) = K.mul a c := by lib_ring

theorem rm2 (a c : R) : K.add (K.mul a K.zero) (K.mul K.zero c) = K.zero := by lib_ring

end Ident

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- Complex numbers: pairs (real part, imaginary part) of Cauchy reals. -/
def Cx : Type := CR K P × CR K P

/-- **Complex numbers form a commutative ring up to ≈.** -/
def cxR : SRing (Cx K P) :=
  let Rr := crR K P F h10
  { eqv := fun z w => Rr.eqv z.1 w.1 ∧ Rr.eqv z.2 w.2
    add := fun z w => (Rr.add z.1 w.1, Rr.add z.2 w.2)
    mul := fun z w => (Rr.add (Rr.mul z.1 w.1) (Rr.neg (Rr.mul z.2 w.2)), Rr.add (Rr.mul z.1 w.2) (Rr.mul z.2 w.1))
    neg := fun z => (Rr.neg z.1, Rr.neg z.2)
    zero := (Rr.zero, Rr.zero)
    one := (Rr.one, Rr.zero)
    refl := fun z => ⟨Rr.refl z.1, Rr.refl z.2⟩
    symm := fun h => ⟨Rr.symm h.1, Rr.symm h.2⟩
    trans := fun h1 h2 => ⟨Rr.trans h1.1 h2.1, Rr.trans h1.2 h2.2⟩
    add_congr := fun h1 h2 => ⟨Rr.add_congr h1.1 h2.1, Rr.add_congr h1.2 h2.2⟩
    mul_congr := fun h1 h2 =>
      ⟨Rr.add_congr (Rr.mul_congr h1.1 h2.1) (Rr.neg_congr (Rr.mul_congr h1.2 h2.2)),
       Rr.add_congr (Rr.mul_congr h1.1 h2.2) (Rr.mul_congr h1.2 h2.1)⟩
    neg_congr := fun h => ⟨Rr.neg_congr h.1, Rr.neg_congr h.2⟩
    add_assoc := fun x y z => ⟨Rr.add_assoc x.1 y.1 z.1, Rr.add_assoc x.2 y.2 z.2⟩
    add_comm := fun x y => ⟨Rr.add_comm x.1 y.1, Rr.add_comm x.2 y.2⟩
    zero_add := fun x => ⟨Rr.zero_add x.1, Rr.zero_add x.2⟩
    add_neg := fun x => ⟨Rr.add_neg x.1, Rr.add_neg x.2⟩
    mul_assoc := fun x y z =>
      ⟨eqv_of_pt K P fun n => ma1 K (x.1.1 n) (x.2.1 n) (y.1.1 n) (y.2.1 n) (z.1.1 n) (z.2.1 n),
       eqv_of_pt K P fun n => ma2 K (x.1.1 n) (x.2.1 n) (y.1.1 n) (y.2.1 n) (z.1.1 n) (z.2.1 n)⟩
    mul_comm := fun x y =>
      ⟨eqv_of_pt K P fun n => mc1 K (x.1.1 n) (x.2.1 n) (y.1.1 n) (y.2.1 n),
       eqv_of_pt K P fun n => mc2 K (x.1.1 n) (x.2.1 n) (y.1.1 n) (y.2.1 n)⟩
    one_mul := fun x =>
      ⟨eqv_of_pt K P fun n => mo1 K (x.1.1 n) (x.2.1 n),
       eqv_of_pt K P fun n => mo2 K (x.1.1 n) (x.2.1 n)⟩
    distrib := fun x y z =>
      ⟨eqv_of_pt K P fun n => md1 K (x.1.1 n) (x.2.1 n) (y.1.1 n) (y.2.1 n) (z.1.1 n) (z.2.1 n),
       eqv_of_pt K P fun n => md2 K (x.1.1 n) (x.2.1 n) (y.1.1 n) (y.2.1 n) (z.1.1 n) (z.2.1 n)⟩ }

/-- the imaginary unit. -/
def I : Cx K P := ((crR K P F h10).zero, (crR K P F h10).one)

theorem i_mul_i : (cxR K P F h10).eqv ((cxR K P F h10).mul (I K P F h10) (I K P F h10))
    ((cxR K P F h10).neg (cxR K P F h10).one) :=
  ⟨eqv_of_pt K P fun _ => ii1 K, eqv_of_pt K P fun _ => ii2 K⟩

/-- complex conjugation. -/
def conj (z : Cx K P) : Cx K P := (z.1, (crR K P F h10).neg z.2)

theorem conj_congr {z w : Cx K P} (h : (cxR K P F h10).eqv z w) :
    (cxR K P F h10).eqv (conj K P F h10 z) (conj K P F h10 w) :=
  ⟨h.1, (crR K P F h10).neg_congr h.2⟩

theorem conj_mul (z w : Cx K P) :
    (cxR K P F h10).eqv (conj K P F h10 ((cxR K P F h10).mul z w))
      ((cxR K P F h10).mul (conj K P F h10 z) (conj K P F h10 w)) :=
  ⟨eqv_of_pt K P fun n => cj1 K (z.1.1 n) (z.2.1 n) (w.1.1 n) (w.2.1 n),
   eqv_of_pt K P fun n => cj2 K (z.1.1 n) (z.2.1 n) (w.1.1 n) (w.2.1 n)⟩

theorem conj_add (z w : Cx K P) :
    (cxR K P F h10).eqv (conj K P F h10 ((cxR K P F h10).add z w))
      ((cxR K P F h10).add (conj K P F h10 z) (conj K P F h10 w)) :=
  ⟨(crR K P F h10).refl _, eqv_of_pt K P fun n => by
    show K.neg (K.add (z.2.1 n) (w.2.1 n)) = K.add (K.neg (z.2.1 n)) (K.neg (w.2.1 n))
    lib_ring⟩

theorem conj_conj (z : Cx K P) : (cxR K P F h10).eqv (conj K P F h10 (conj K P F h10 z)) z :=
  ⟨(crR K P F h10).refl _, eqv_of_pt K P fun n => nn1 K (z.2.1 n)⟩

/-- the squared absolute value |z|² = x² + y² (a Cauchy real). -/
def nsq (z : Cx K P) : CR K P :=
  (crR K P F h10).add ((crR K P F h10).mul z.1 z.1) ((crR K P F h10).mul z.2 z.2)

theorem nsq_mul (z w : Cx K P) :
    (crR K P F h10).eqv (nsq K P F h10 ((cxR K P F h10).mul z w))
      ((crR K P F h10).mul (nsq K P F h10 z) (nsq K P F h10 w)) :=
  eqv_of_pt K P fun n => nm K (z.1.1 n) (z.2.1 n) (w.1.1 n) (w.2.1 n)

theorem mul_conj (z : Cx K P) :
    (cxR K P F h10).eqv ((cxR K P F h10).mul z (conj K P F h10 z)) (nsq K P F h10 z, (crR K P F h10).zero) :=
  ⟨eqv_of_pt K P fun n => mj1 K (z.1.1 n) (z.2.1 n), eqv_of_pt K P fun n => mj2 K (z.1.1 n) (z.2.1 n)⟩

/-- the real line inside C. -/
def ofReal (x : CR K P) : Cx K P := (x, (crR K P F h10).zero)

theorem ofReal_add (x y : CR K P) :
    (cxR K P F h10).eqv ((cxR K P F h10).add (ofReal K P F h10 x) (ofReal K P F h10 y))
      (ofReal K P F h10 ((crR K P F h10).add x y)) :=
  ⟨(crR K P F h10).refl _, (crR K P F h10).zero_add _⟩

theorem ofReal_mul (x y : CR K P) :
    (cxR K P F h10).eqv ((cxR K P F h10).mul (ofReal K P F h10 x) (ofReal K P F h10 y))
      (ofReal K P F h10 ((crR K P F h10).mul x y)) :=
  ⟨eqv_of_pt K P fun n => rm1 K (x.1 n) (y.1 n), eqv_of_pt K P fun n => rm2 K (x.1 n) (y.1 n)⟩

end LibCxReal

/-- Complex numbers over the Cauchy reals of ℚ. -/
def LibCxReal.complexQ : LibCReal.SRing (LibCxReal.Cx LibRat.ratR LibRat.ratPos) :=
  LibCxReal.cxR LibRat.ratR LibRat.ratPos LibRat.ratOF LibRat.one_ne_zero

#print axioms LibCxReal.cxR
#print axioms LibCxReal.i_mul_i
#print axioms LibCxReal.conj_congr
#print axioms LibCxReal.conj_mul
#print axioms LibCxReal.conj_add
#print axioms LibCxReal.conj_conj
#print axioms LibCxReal.nsq_mul
#print axioms LibCxReal.mul_conj
#print axioms LibCxReal.ofReal_add
#print axioms LibCxReal.ofReal_mul
#print axioms LibCxReal.complexQ
