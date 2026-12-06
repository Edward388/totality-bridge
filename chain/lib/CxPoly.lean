/-
  lib/CxPoly.lean — T46 shared library: polynomials over rings up to ≈ (SRing), with real and complex coefficients.
    evS S p x              Horner value c₀ + x(c₁ + x(…)) in any SRing
    LEqv S p q             coefficientwise ≈;  evS_congr: LEqv p q, x ≈ x' ⇒ evS p x ≈ evS q x'
    addS, mulCS, mulS      sum, scalar multiple, product of coefficient lists (any SRing)
    snap p n               the n-th terms of the Cauchy coefficients (a polynomial over K)
    ev_pt                  (evS (crR) p x)_n = LibPoly.ev (snap p n) (x_n): real evaluation is pointwise
    ev_addR, ev_mulCR, ev_mulR   values of sums and products of real polynomials (≈)
    ev_ofR                 a polynomial over K evaluated at a real: (evS (map ofR p) x)_n = ev p (x_n)
    evC_ofReal             a real polynomial at a real point is the same in C: evS cxR (map ofReal p) (ofReal x) ≈ ofReal (evS crR p x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxReal
import lib.Poly

namespace LibCxPoly
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCxReal LibPoly

section Gen
variable {T : Type} (S : SRing T)

def evS : List T → T → T
  | [], _ => S.zero
  | c :: p, x => S.add c (S.mul x (evS p x))

def LEqv : List T → List T → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: p, b :: q => S.eqv a b ∧ LEqv p q

theorem evS_congr {x x' : T} (hx : S.eqv x x') : ∀ p q : List T, LEqv S p q → S.eqv (evS S p x) (evS S q x')
  | [], [], _ => S.refl _
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: p, _ :: q, h => S.add_congr h.1 (S.mul_congr hx (evS_congr hx p q h.2))

theorem leqv_refl : ∀ p : List T, LEqv S p p
  | [] => trivial
  | a :: p => ⟨S.refl a, leqv_refl p⟩

def addS : List T → List T → List T
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => S.add a b :: addS p q

def mulCS (c : T) (p : List T) : List T := p.map (S.mul c)

def mulS : List T → List T → List T
  | [], _ => []
  | a :: p, q => addS S (mulCS S a q) (S.zero :: mulS p q)

end Gen

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def snap (p : List (CR K P)) (n : Nat) : List R := p.map (fun c => c.1 n)

theorem ev_pt (x : CR K P) (n : Nat) : ∀ p : List (CR K P),
    (evS (crR K P F h10) p x).1 n = ev K (snap K P p n) (x.1 n)
  | [] => rfl
  | c :: p => by
    show K.add (c.1 n) (K.mul (x.1 n) ((evS (crR K P F h10) p x).1 n)) = K.add (c.1 n) (K.mul (x.1 n) (ev K (snap K P p n) (x.1 n)))
    rw [ev_pt x n p]

theorem snap_add (n : Nat) : ∀ p q : List (CR K P),
    snap K P (addS (crR K P F h10) p q) n = addP K (snap K P p n) (snap K P q n)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    show K.add (a.1 n) (b.1 n) :: snap K P (addS (crR K P F h10) p q) n = K.add (a.1 n) (b.1 n) :: addP K (snap K P p n) (snap K P q n)
    rw [snap_add n p q]

theorem snap_mulC (c : CR K P) (n : Nat) : ∀ p : List (CR K P),
    snap K P (mulCS (crR K P F h10) c p) n = mulC K (c.1 n) (snap K P p n)
  | [] => rfl
  | a :: p => by
    show K.mul (c.1 n) (a.1 n) :: snap K P (mulCS (crR K P F h10) c p) n = K.mul (c.1 n) (a.1 n) :: mulC K (c.1 n) (snap K P p n)
    rw [snap_mulC c n p]

theorem snap_mul (n : Nat) : ∀ p q : List (CR K P),
    snap K P (mulS (crR K P F h10) p q) n = mulP K (snap K P p n) (snap K P q n)
  | [], _ => rfl
  | a :: p, q => by
    show snap K P (addS (crR K P F h10) (mulCS (crR K P F h10) a q) ((crR K P F h10).zero :: mulS (crR K P F h10) p q)) n
      = addP K (mulC K (a.1 n) (snap K P q n)) (K.zero :: mulP K (snap K P p n) (snap K P q n))
    rw [snap_add, snap_mulC, ← snap_mul n p q]
    rfl

theorem ev_addR (x : CR K P) (p q : List (CR K P)) :
    (crR K P F h10).eqv (evS (crR K P F h10) (addS (crR K P F h10) p q) x)
      ((crR K P F h10).add (evS (crR K P F h10) p x) (evS (crR K P F h10) q x)) :=
  eqv_of_pt K P fun n => by
    show (evS (crR K P F h10) (addS (crR K P F h10) p q) x).1 n
      = K.add ((evS (crR K P F h10) p x).1 n) ((evS (crR K P F h10) q x).1 n)
    rw [ev_pt, ev_pt, ev_pt, snap_add, ev_addP]

theorem ev_mulCR (c x : CR K P) (p : List (CR K P)) :
    (crR K P F h10).eqv (evS (crR K P F h10) (mulCS (crR K P F h10) c p) x)
      ((crR K P F h10).mul c (evS (crR K P F h10) p x)) :=
  eqv_of_pt K P fun n => by
    show (evS (crR K P F h10) (mulCS (crR K P F h10) c p) x).1 n = K.mul (c.1 n) ((evS (crR K P F h10) p x).1 n)
    rw [ev_pt, ev_pt, snap_mulC, ev_mulC]

theorem ev_mulR (x : CR K P) (p q : List (CR K P)) :
    (crR K P F h10).eqv (evS (crR K P F h10) (mulS (crR K P F h10) p q) x)
      ((crR K P F h10).mul (evS (crR K P F h10) p x) (evS (crR K P F h10) q x)) :=
  eqv_of_pt K P fun n => by
    show (evS (crR K P F h10) (mulS (crR K P F h10) p q) x).1 n
      = K.mul ((evS (crR K P F h10) p x).1 n) ((evS (crR K P F h10) q x).1 n)
    rw [ev_pt, ev_pt, ev_pt, snap_mul, ev_mulP]

theorem snap_ofR (n : Nat) : ∀ p : List R, snap K P (p.map (ofR K P)) n = p
  | [] => rfl
  | a :: p => by
    show a :: snap K P (p.map (ofR K P)) n = a :: p
    rw [snap_ofR n p]

theorem ev_ofR (p : List R) (x : CR K P) (n : Nat) :
    (evS (crR K P F h10) (p.map (ofR K P)) x).1 n = ev K p (x.1 n) := by
  rw [ev_pt, snap_ofR]

theorem evC_ofReal (x : CR K P) : ∀ p : List (CR K P),
    (cxR K P F h10).eqv (evS (cxR K P F h10) (p.map (ofReal K P F h10)) (ofReal K P F h10 x))
      (ofReal K P F h10 (evS (crR K P F h10) p x))
  | [] => (cxR K P F h10).refl _
  | a :: p => by
    let Cr := cxR K P F h10
    have ih := evC_ofReal x p
    have s1 := Cr.add_congr (Cr.refl (ofReal K P F h10 a)) (Cr.mul_congr (Cr.refl (ofReal K P F h10 x)) ih)
    have s2 := Cr.add_congr (Cr.refl (ofReal K P F h10 a)) (ofReal_mul K P F h10 x (evS (crR K P F h10) p x))
    have s3 := ofReal_add K P F h10 a ((crR K P F h10).mul x (evS (crR K P F h10) p x))
    exact Cr.trans s1 (Cr.trans s2 s3)

end LibCxPoly

#print axioms LibCxPoly.evS_congr
#print axioms LibCxPoly.leqv_refl
#print axioms LibCxPoly.ev_pt
#print axioms LibCxPoly.snap_add
#print axioms LibCxPoly.snap_mulC
#print axioms LibCxPoly.snap_mul
#print axioms LibCxPoly.ev_addR
#print axioms LibCxPoly.ev_mulCR
#print axioms LibCxPoly.ev_mulR
#print axioms LibCxPoly.snap_ofR
#print axioms LibCxPoly.ev_ofR
#print axioms LibCxPoly.evC_ofReal
