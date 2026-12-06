/-
  lib/Poly.lean — T46 shared library, cycle 8: univariate polynomials (coefficient lists), remainder theorem, number of roots.

  Polynomial = coefficient list, lowest degree first: [c₀, c₁, …] ↦ c₀ + x(c₁ + x(…)) (Horner).  K : DetChain.CRing R.
    ev p x                       value
    addP, mulC, mulP             sum, scalar multiple, product  (ev_addP, ev_mulC, ev_mulP: agree with values)
    divLin a p = (q, r)          synthetic division:  ev p x = (x − a)·ev q x + r     (div_spec)
    remainder                    r = ev p a                                    (remainder theorem)
    factor                       ev p a = 0 ⇒ ev p x = (x − a)·ev q x           (factor theorem)
    len_quot'                    |q| = |p| − 1  (if p = c :: p' then |q| = |p'|)
    allZ_of_roots                over an integral domain, |p| ≤ |l|, elements of l distinct and all roots ⇒ all coefficients are 0
    roots_lt                     over an integral domain, if not all coefficients of p are 0, the number of distinct roots < |p| (≤ degree + 1)

  Lean 4 core only, proofs by hand, no axioms. Ring computations via lib_ring.
-/
import lib.RingTac

namespace LibPoly
open DetChain LibRing

variable {R : Type} (K : CRing R)

def ev (p : List R) (x : R) : R :=
  match p with
  | [] => K.zero
  | c :: p => K.add c (K.mul x (ev p x))

def addP : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => K.add a b :: addP p q

def mulC (c : R) (p : List R) : List R := p.map (K.mul c)

def mulP : List R → List R → List R
  | [], _ => []
  | a :: p, q => addP K (mulC K a q) (K.zero :: mulP p q)

theorem ev_nil (x : R) : ev K [] x = K.zero := rfl
theorem ev_cons (c : R) (p : List R) (x : R) : ev K (c :: p) x = K.add c (K.mul x (ev K p x)) := rfl

theorem ev_addP (x : R) : ∀ p q : List R, ev K (addP K p q) x = K.add (ev K p x) (ev K q x)
  | [], q => (K.zero_add _).symm
  | _ :: _, [] => (add_zero' K _).symm
  | a :: p, b :: q => by
    show K.add (K.add a b) (K.mul x (ev K (addP K p q) x))
      = K.add (K.add a (K.mul x (ev K p x))) (K.add b (K.mul x (ev K q x)))
    rw [ev_addP x p q]; lib_ring

theorem ev_mulC (c x : R) : ∀ p : List R, ev K (mulC K c p) x = K.mul c (ev K p x)
  | [] => (mul_zero K c).symm
  | a :: p => by
    show K.add (K.mul c a) (K.mul x (ev K (mulC K c p) x)) = K.mul c (K.add a (K.mul x (ev K p x)))
    rw [ev_mulC c x p]; lib_ring

theorem ev_mulP (x : R) : ∀ p q : List R, ev K (mulP K p q) x = K.mul (ev K p x) (ev K q x)
  | [], q => (zero_mul' K _).symm
  | a :: p, q => by
    show ev K (addP K (mulC K a q) (K.zero :: mulP K p q)) x = K.mul (K.add a (K.mul x (ev K p x))) (ev K q x)
    rw [ev_addP, ev_mulC, ev_cons, ev_mulP x p q]; lib_ring

/-! ## Synthetic division -/

def divLin (a : R) : List R → List R × R
  | [] => ([], K.zero)
  | [c] => ([], c)
  | c :: d :: p => (((divLin a (d :: p)).2) :: (divLin a (d :: p)).1, K.add c (K.mul a (divLin a (d :: p)).2))

/-- p(x) = (x − a) q(x) + r. -/
theorem div_spec (a x : R) : ∀ p : List R,
    ev K p x = K.add (K.mul (sub K x a) (ev K (divLin K a p).1 x)) (divLin K a p).2
  | [] => by show K.zero = K.add (K.mul (sub K x a) K.zero) K.zero; lib_ring
  | [c] => by show K.add c (K.mul x K.zero) = K.add (K.mul (sub K x a) K.zero) c; lib_ring
  | c :: d :: p => by
    show K.add c (K.mul x (ev K (d :: p) x))
      = K.add (K.mul (sub K x a) (K.add (divLin K a (d :: p)).2 (K.mul x (ev K (divLin K a (d :: p)).1 x))))
          (K.add c (K.mul a (divLin K a (d :: p)).2))
    rw [div_spec a x (d :: p)]; lib_ring

/-- **Remainder theorem.** -/
theorem remainder (a : R) (p : List R) : (divLin K a p).2 = ev K p a := by
  rw [div_spec K a a p]; lib_ring

/-- **Factor theorem.** -/
theorem factor (a x : R) (p : List R) (h : ev K p a = K.zero) :
    ev K p x = K.mul (sub K x a) (ev K (divLin K a p).1 x) := by
  rw [div_spec K a x p, remainder, h]; lib_ring

/-- The quotient has one fewer coefficient. -/
theorem len_quot' (a : R) : ∀ (c : R) (p : List R), ((divLin K a (c :: p)).1).length = p.length
  | _, [] => rfl
  | _, d :: p => by
    show ((divLin K a (d :: p)).1).length + 1 = p.length + 1
    rw [len_quot' a d p]

/-! ## Number of roots -/

/-- All coefficients are 0. -/
def AllZ : List R → Prop
  | [] => True
  | c :: p => c = K.zero ∧ AllZ p

/-- Elements are pairwise distinct. -/
def Dist : List R → Prop
  | [] => True
  | a :: l => (∀ b, b ∈ l → b ≠ a) ∧ Dist l

theorem allZ_of_quot (a : R) : ∀ p : List R,
    AllZ K (divLin K a p).1 → (divLin K a p).2 = K.zero → AllZ K p
  | [], _, _ => trivial
  | [_], _, hr => ⟨hr, trivial⟩
  | c :: d :: p, hq, hr => by
    have hq' : (divLin K a (d :: p)).2 = K.zero ∧ AllZ K (divLin K a (d :: p)).1 := hq
    have hr' : K.add c (K.mul a (divLin K a (d :: p)).2) = K.zero := hr
    rw [hq'.1, mul_zero, add_zero'] at hr'
    exact ⟨hr', allZ_of_quot a (d :: p) hq'.2 hq'.1⟩

theorem le_zero_nil {p : List R} (h : p.length ≤ 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons _ _ => exact absurd h (Nat.not_succ_le_zero _)

/-- **More roots than the degree implies the zero polynomial.** -/
theorem allZ_of_roots (hK : NoZD K) : ∀ (l p : List R), Dist l → p.length ≤ l.length →
    (∀ x, x ∈ l → ev K p x = K.zero) → AllZ K p
  | [], p, _, hl, _ => by rw [le_zero_nil hl]; trivial
  | _ :: _, [], _, _, _ => trivial
  | a :: l, c :: p, hd, hl, hr => by
    have ha : ev K (c :: p) a = K.zero := hr a (List.Mem.head l)
    apply allZ_of_quot K a (c :: p) _ (by rw [remainder]; exact ha)
    apply allZ_of_roots hK l (divLin K a (c :: p)).1 hd.2
    · rw [len_quot']; exact Nat.le_of_succ_le_succ hl
    · intro b hb
      have e := factor K a b (c :: p) ha
      rw [hr b (List.Mem.tail a hb)] at e
      cases hK _ _ e.symm with
      | inl h0 =>
        have hba : b = a := by
          have : b = K.add (sub K b a) a := by lib_ring
          rw [this, h0, K.zero_add]
        exact absurd hba (hd.1 b hb)
      | inr h1 => exact h1

/-- **Number of roots < number of coefficients.** A nonzero polynomial has at most (|p| − 1) distinct roots. -/
theorem roots_lt (hK : NoZD K) (p l : List R) (hp : ¬ AllZ K p) (hd : Dist l)
    (hr : ∀ x, x ∈ l → ev K p x = K.zero) : l.length < p.length := by
  cases Nat.lt_or_ge l.length p.length with
  | inl h => exact h
  | inr h => exact absurd (allZ_of_roots K hK l p hd h hr) hp

end LibPoly

#print axioms LibPoly.ev_mulP
#print axioms LibPoly.div_spec
#print axioms LibPoly.remainder
#print axioms LibPoly.factor
#print axioms LibPoly.allZ_of_roots
#print axioms LibPoly.roots_lt
