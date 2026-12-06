/-
  lib/CRealOrd.lean — T46 shared library: order on the Cauchy reals (any ordered field (K, P, F), 1 ≠ 0).
    RPos x       x is positive: some e > 0 has e ≤ x_n for all large n
    NonNeg x     x is nonnegative: for every e > 0, −e ≤ x_n for all large n
    Apart x y    x # y: y − x or x − y is positive
    pos_congr, nonneg_congr       both respect ≈
    pos_nonneg, pos_add, nonneg_add, pos_mul, ofR_pos
    pos_ne_zero                   a positive real is not ≈ 0;  apart_ne: x # y ⇒ not x ≈ y
    nsq_nonneg                    |z|² ≥ 0 for complex z (LibCxReal)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxReal

namespace LibCRealOrd
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCxReal

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def RPos (x : CR K P) : Prop := ∃ e, PosE K P e ∧ ∃ N, ∀ n, N ≤ n → le K P e (x.1 n)

def NonNeg (x : CR K P) : Prop := ∀ e, PosE K P e → ∃ N, ∀ n, N ≤ n → le K P (K.neg e) (x.1 n)

def Apart (x y : CR K P) : Prop :=
  RPos K P ((crR K P F h10).add y ((crR K P F h10).neg x)) ∨ RPos K P ((crR K P F h10).add x ((crR K P F h10).neg y))

section Ident
theorem i_congr (x y h : R) :
    sub K y h = K.add (sub K x (K.add h h)) (sub K h (sub K x y)) := by unfold sub; lib_ring
theorem i_nncongr (x y h : R) :
    sub K y (K.neg (K.add h h)) = K.add (sub K x (K.neg h)) (sub K h (sub K x y)) := by unfold sub; lib_ring
theorem i_posnn (x e e' : R) : sub K x (K.neg e) = K.add (sub K x e') (K.add e' e) := by unfold sub; lib_ring
theorem i_posadd (x y h : R) :
    sub K (K.add x y) h = K.add (sub K x (K.add h h)) (sub K y (K.neg h)) := by unfold sub; lib_ring
theorem i_nnadd (x y h : R) :
    sub K (K.add x y) (K.neg (K.add h h)) = K.add (sub K x (K.neg h)) (sub K y (K.neg h)) := by unfold sub; lib_ring
theorem i_mul (x y e e' : R) :
    sub K (K.mul x y) (K.mul e e') = K.add (K.mul (sub K x e) y) (K.mul e (sub K y e')) := by unfold sub; lib_ring
theorem i_back (y e' : R) : K.add (sub K y e') e' = y := by unfold sub; lib_ring
theorem i_ne (x h : R) :
    K.neg h = K.add (sub K h (sub K x K.zero)) (sub K x (K.add h h)) := by unfold sub; lib_ring
theorem i_sq (v e : R) : sub K v (K.neg e) = K.add v e := by unfold sub; lib_ring
theorem i_subz (v : R) : sub K v K.zero = v := by unfold sub; lib_ring
end Ident

theorem pos_congr {x y : CR K P} (hx : RPos K P x) (hxy : (crR K P F h10).eqv x y) : RPos K P y := by
  obtain ⟨e, he, N, hN⟩ := hx
  have hh := half_pos K P F he
  obtain ⟨N2, hN2⟩ := hxy (half K P F e) hh
  refine ⟨half K P F e, hh, N + N2, fun n hn => ?_⟩
  have a := hN n (le_l hn)
  have b := (hN2 n (le_r hn)).1
  show P.nn (sub K (y.1 n) (half K P F e))
  rw [i_congr K (x.1 n) (y.1 n) (half K P F e), half_add K P F he]
  exact P.nn_add _ _ a b

theorem nonneg_congr {x y : CR K P} (hx : NonNeg K P x) (hxy : (crR K P F h10).eqv x y) : NonNeg K P y := by
  intro e he
  have hh := half_pos K P F he
  obtain ⟨N, hN⟩ := hx (half K P F e) hh
  obtain ⟨N2, hN2⟩ := hxy (half K P F e) hh
  refine ⟨N + N2, fun n hn => ?_⟩
  have a := hN n (le_l hn)
  have b := (hN2 n (le_r hn)).1
  show P.nn (sub K (y.1 n) (K.neg e))
  rw [← half_add K P F he, i_nncongr K (x.1 n) (y.1 n) (half K P F e)]
  exact P.nn_add _ _ a b

theorem pos_nonneg {x : CR K P} (hx : RPos K P x) : NonNeg K P x := by
  obtain ⟨e', he', N, hN⟩ := hx
  intro e he
  refine ⟨N, fun n hn => ?_⟩
  show P.nn (sub K (x.1 n) (K.neg e))
  rw [i_posnn K (x.1 n) e e']
  exact P.nn_add _ _ (hN n hn) (P.nn_add _ _ he'.1 he.1)

theorem pos_add {x y : CR K P} (hx : RPos K P x) (hy : NonNeg K P y) : RPos K P ((crR K P F h10).add x y) := by
  obtain ⟨e, he, N, hN⟩ := hx
  have hh := half_pos K P F he
  obtain ⟨N2, hN2⟩ := hy (half K P F e) hh
  refine ⟨half K P F e, hh, N + N2, fun n hn => ?_⟩
  show P.nn (sub K (K.add (x.1 n) (y.1 n)) (half K P F e))
  rw [i_posadd K (x.1 n) (y.1 n) (half K P F e), half_add K P F he]
  exact P.nn_add _ _ (hN n (le_l hn)) (hN2 n (le_r hn))

theorem nonneg_add {x y : CR K P} (hx : NonNeg K P x) (hy : NonNeg K P y) :
    NonNeg K P ((crR K P F h10).add x y) := by
  intro e he
  have hh := half_pos K P F he
  obtain ⟨N, hN⟩ := hx (half K P F e) hh
  obtain ⟨N2, hN2⟩ := hy (half K P F e) hh
  refine ⟨N + N2, fun n hn => ?_⟩
  show P.nn (sub K (K.add (x.1 n) (y.1 n)) (K.neg e))
  rw [← half_add K P F he, i_nnadd K (x.1 n) (y.1 n) (half K P F e)]
  exact P.nn_add _ _ (hN n (le_l hn)) (hN2 n (le_r hn))

theorem mul_ne_zero' (G : LibOF.OF K P) {a b : R} (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := fun h => by
  apply hb
  have e1 : K.mul (G.inv a) (K.mul a b) = b := by
    rw [← K.mul_assoc, K.mul_comm (G.inv a) a, G.mul_inv a ha, K.one_mul]
  rw [← e1, h, K.mul_comm]; exact DetChain.zero_mul' K _

theorem pos_mul {x y : CR K P} (hx : RPos K P x) (hy : RPos K P y) : RPos K P ((crR K P F h10).mul x y) := by
  obtain ⟨e, he, N, hN⟩ := hx
  obtain ⟨e', he', N2, hN2⟩ := hy
  refine ⟨K.mul e e', ⟨P.nn_mul _ _ he.1 he'.1, mul_ne_zero' K P F he.2 he'.2⟩, N + N2, fun n hn => ?_⟩
  have a := hN n (le_l hn)
  have b := hN2 n (le_r hn)
  have yn : P.nn (y.1 n) := by
    rw [← i_back K (y.1 n) e']; exact P.nn_add _ _ b he'.1
  show P.nn (sub K (K.mul (x.1 n) (y.1 n)) (K.mul e e'))
  rw [i_mul K (x.1 n) (y.1 n) e e']
  exact P.nn_add _ _ (P.nn_mul _ _ a yn) (P.nn_mul _ _ he.1 b)

theorem ofR_pos {e : R} (he : PosE K P e) : RPos K P (ofR K P e) :=
  ⟨e, he, 0, fun _ _ => le_refl K P e⟩

theorem pos_ne_zero {x : CR K P} (hx : RPos K P x) : ¬ (crR K P F h10).eqv x (crR K P F h10).zero := by
  intro hz
  obtain ⟨e, he, N, hN⟩ := hx
  have hh := half_pos K P F he
  obtain ⟨N2, hN2⟩ := hz (half K P F e) hh
  have a := hN (N + N2) (le_l (Nat.le_refl _))
  have b := (hN2 (N + N2) (le_r (Nat.le_refl _))).1
  have c : P.nn (K.neg (half K P F e)) := by
    rw [i_ne K (x.1 (N + N2)) (half K P F e), half_add K P F he]
    exact P.nn_add _ _ b a
  exact hh.2 (F.antisymm _ hh.1 c)

theorem apart_ne {x y : CR K P} (h : Apart K P F h10 x y) : ¬ (crR K P F h10).eqv x y := by
  intro hxy
  let Rr := crR K P F h10
  cases h with
  | inl hp =>
    apply pos_ne_zero K P F h10 hp
    exact Rr.trans (Rr.add_congr (Rr.symm hxy) (Rr.refl _)) (Rr.add_neg x)
  | inr hp =>
    apply pos_ne_zero K P F h10 hp
    exact Rr.trans (Rr.add_congr hxy (Rr.refl _)) (Rr.add_neg y)

theorem nsq_nonneg (z : Cx K P) : NonNeg K P (nsq K P F h10 z) := by
  intro e he
  refine ⟨0, fun n _ => ?_⟩
  show P.nn (sub K (K.add (K.mul (z.1.1 n) (z.1.1 n)) (K.mul (z.2.1 n) (z.2.1 n))) (K.neg e))
  rw [i_sq]
  exact P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) he.1

end LibCRealOrd

#print axioms LibCRealOrd.pos_congr
#print axioms LibCRealOrd.nonneg_congr
#print axioms LibCRealOrd.pos_nonneg
#print axioms LibCRealOrd.pos_add
#print axioms LibCRealOrd.nonneg_add
#print axioms LibCRealOrd.mul_ne_zero'
#print axioms LibCRealOrd.pos_mul
#print axioms LibCRealOrd.ofR_pos
#print axioms LibCRealOrd.pos_ne_zero
#print axioms LibCRealOrd.apart_ne
#print axioms LibCRealOrd.nsq_nonneg
