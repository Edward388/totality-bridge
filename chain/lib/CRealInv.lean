/-
  lib/CRealInv.lean — T46 shared library: the Cauchy reals are a field up to ≈, and so are the complex numbers.
    nn_ge, ne_ge, inv_le      in an ordered field: e > 0, e ≤ a ⇒ a ≥ 0, a ≠ 0, 0 ≤ 1/a ≤ 1/e
    inv_close                 e ≤ a, b and |a − b| ≤ ε e² ⇒ |1/a − 1/b| ≤ ε
    eqv_shift                 a Cauchy sequence is ≈ to its shift by N
    pos_inv                   x > 0 ⇒ ∃ y, x y ≈ 1   (y_n = 1/x_(n+N))
    apart_inv                 x # 0 ⇒ ∃ y, x y ≈ 1
    cx_inv                    |z|² # 0 ⇒ ∃ w, z w ≈ 1   (w = z̄ · (1/|z|²))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRealOrd
import lib.LinComb

namespace LibCRealInv
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCxReal LibCRealOrd

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

section Field

theorem nn_ge {e a : R} (he : P.nn e) (ha : le K P e a) : P.nn a := by
  have h : a = K.add (sub K a e) e := by unfold sub; lib_ring
  rw [h]; exact P.nn_add _ _ ha he

theorem ne_ge (G : LibOF.OF K P) {e a : R} (he : PosE K P e) (ha : le K P e a) : a ≠ K.zero := fun h0 => by
  have ha' : P.nn (sub K a e) := ha
  rw [h0] at ha'
  have h : sub K K.zero e = K.neg e := by unfold sub; lib_ring
  rw [h] at ha'
  exact he.2 (G.antisymm e he.1 ha')

theorem inv_le {e a : R} (he : PosE K P e) (ha : le K P e a) :
    P.nn (F.inv a) ∧ le K P (F.inv a) (F.inv e) := by
  have na := nn_ge K P he.1 ha
  have a0 := ne_ge K P F he ha
  have ia := LibOF.nn_inv K P F a na a0
  have ie := LibOF.nn_inv K P F e he.1 he.2
  refine ⟨ia, ?_⟩
  show P.nn (sub K (F.inv e) (F.inv a))
  have h1 := F.mul_inv a a0
  have h2 := F.mul_inv e he.2
  have key : sub K (F.inv e) (F.inv a) = K.mul (K.mul (sub K a e) (F.inv a)) (F.inv e) := by
    lib_lc K [h1, h2] [K.neg (F.inv e), F.inv a]
  rw [key]
  exact P.nn_mul _ _ (P.nn_mul _ _ ha ia) ie

theorem inv_close_one {e a b ε : R} (he : PosE K P e) (hε : PosE K P ε) (ha : le K P e a) (hb : le K P e b)
    (hc : P.nn (sub K (K.mul ε (K.mul e e)) (sub K b a))) :
    P.nn (sub K ε (sub K (F.inv a) (F.inv b))) := by
  have ⟨ia, la⟩ := inv_le K P F he ha
  have ⟨ib, lb⟩ := inv_le K P F he hb
  have ie := LibOF.nn_inv K P F e he.1 he.2
  have h1 := F.mul_inv a (ne_ge K P F he ha)
  have h2 := F.mul_inv b (ne_ge K P F he hb)
  have h3 := F.mul_inv e he.2
  have key : sub K ε (sub K (F.inv a) (F.inv b)) =
      K.add (K.mul (sub K (K.mul ε (K.mul e e)) (sub K b a)) (K.mul (F.inv a) (F.inv b)))
        (K.mul (K.mul ε (K.mul e e)) (sub K (K.mul (F.inv e) (F.inv e)) (K.mul (F.inv a) (F.inv b)))) := by
    lib_lc K [h1, h2, h3] [K.neg (F.inv b), F.inv a, K.neg (K.mul ε (K.add (K.mul e (F.inv e)) K.one))]
  have m : sub K (K.mul (F.inv e) (F.inv e)) (K.mul (F.inv a) (F.inv b)) =
      K.add (K.mul (sub K (F.inv e) (F.inv a)) (F.inv e)) (K.mul (F.inv a) (sub K (F.inv e) (F.inv b))) := by
    unfold sub; lib_ring
  rw [key, m]
  exact P.nn_add _ _ (P.nn_mul _ _ hc (P.nn_mul _ _ ia ib))
    (P.nn_mul _ _ (P.nn_mul _ _ hε.1 (P.nn_mul _ _ he.1 he.1))
      (P.nn_add _ _ (P.nn_mul _ _ la ie) (P.nn_mul _ _ ia lb)))

theorem inv_close {e a b ε : R} (he : PosE K P e) (hε : PosE K P ε) (ha : le K P e a) (hb : le K P e b)
    (hc : Close K P (K.mul ε (K.mul e e)) a b) : Close K P ε (F.inv a) (F.inv b) :=
  ⟨inv_close_one K P F he hε ha hb hc.2, inv_close_one K P F he hε hb ha hc.1⟩

end Field

theorem eqv_shift (x : CR K P) (N : Nat) : Eqv K P x.1 (fun n => x.1 (n + N)) := fun ε hε => by
  obtain ⟨M, hM⟩ := x.2 ε hε
  exact ⟨M, fun n hn => hM n (n + N) hn (Nat.le_trans hn (Nat.le_add_right n N))⟩

theorem cauchy_shift (x : CR K P) (N : Nat) : Cauchy K P (fun n => x.1 (n + N)) := fun ε hε => by
  obtain ⟨M, hM⟩ := x.2 ε hε
  exact ⟨M, fun m n hm hn => hM (m + N) (n + N) (Nat.le_trans hm (Nat.le_add_right m N))
    (Nat.le_trans hn (Nat.le_add_right n N))⟩

def invS (x : CR K P) (N : Nat) : Nat → R := fun n => F.inv (x.1 (n + N))

theorem cauchy_inv (x : CR K P) {e : R} (N : Nat) (he : PosE K P e) (hN : ∀ n, N ≤ n → le K P e (x.1 n)) :
    Cauchy K P (invS K P F x N) := fun ε hε => by
  have hδ : PosE K P (K.mul ε (K.mul e e)) :=
    ⟨P.nn_mul _ _ hε.1 (P.nn_mul _ _ he.1 he.1),
     mul_ne_zero' K P F hε.2 (mul_ne_zero' K P F he.2 he.2)⟩
  obtain ⟨M, hM⟩ := x.2 _ hδ
  exact ⟨M, fun m n hm hn => inv_close K P F he hε (hN (m + N) (Nat.le_add_left N m)) (hN (n + N) (Nat.le_add_left N n))
    (hM (m + N) (n + N) (Nat.le_trans hm (Nat.le_add_right m N)) (Nat.le_trans hn (Nat.le_add_right n N)))⟩

theorem pos_inv (x : CR K P) (hx : RPos K P x) :
    ∃ y : CR K P, (crR K P F h10).eqv ((crR K P F h10).mul x y) (crR K P F h10).one := by
  obtain ⟨e, he, N, hN⟩ := hx
  let Rr := crR K P F h10
  let x' : CR K P := ⟨fun n => x.1 (n + N), cauchy_shift K P x N⟩
  let y : CR K P := ⟨invS K P F x N, cauchy_inv K P F x N he hN⟩
  have hs : Rr.eqv x x' := eqv_shift K P x N
  refine ⟨y, Rr.trans (Rr.mul_congr hs (Rr.refl y)) ?_⟩
  exact eqv_of_pt K P fun n => F.mul_inv _ (ne_ge K P F he (hN (n + N) (Nat.le_add_left N n)))

theorem i_negmul (a b : R) : K.mul a (K.neg b) = K.mul (K.neg a) b := by lib_ring
theorem i_zn (a : R) : K.add K.zero (K.neg a) = K.neg a := by lib_ring
theorem i_nz (a : R) : K.add a (K.neg K.zero) = a := by lib_ring

theorem apart_inv (x : CR K P) (h : Apart K P F h10 x (crR K P F h10).zero) :
    ∃ y : CR K P, (crR K P F h10).eqv ((crR K P F h10).mul x y) (crR K P F h10).one := by
  let Rr := crR K P F h10
  cases h with
  | inl hp =>
    have hn : RPos K P (Rr.neg x) := pos_congr K P F h10 hp (eqv_of_pt K P fun n => i_zn K (x.1 n))
    obtain ⟨y, hy⟩ := pos_inv K P F h10 (Rr.neg x) hn
    have hm : Rr.eqv (Rr.mul x (Rr.neg y)) (Rr.mul (Rr.neg x) y) :=
      eqv_of_pt K P fun n => i_negmul K (x.1 n) (y.1 n)
    exact ⟨Rr.neg y, Rr.trans hm hy⟩
  | inr hp =>
    exact pos_inv K P F h10 x (pos_congr K P F h10 hp (eqv_of_pt K P fun n => i_nz K (x.1 n)))

theorem cx_inv (z : Cx K P) (h : Apart K P F h10 (nsq K P F h10 z) (crR K P F h10).zero) :
    ∃ w : Cx K P, (cxR K P F h10).eqv ((cxR K P F h10).mul z w) (cxR K P F h10).one := by
  let Rr := crR K P F h10
  let Cr := cxR K P F h10
  obtain ⟨y, hy⟩ := apart_inv K P F h10 _ h
  refine ⟨Cr.mul (conj K P F h10 z) (ofReal K P F h10 y), ?_⟩
  refine Cr.trans (Cr.symm (Cr.mul_assoc z (conj K P F h10 z) (ofReal K P F h10 y))) ?_
  refine Cr.trans (Cr.mul_congr (mul_conj K P F h10 z) (Cr.refl (ofReal K P F h10 y))) ?_
  refine Cr.trans (ofReal_mul K P F h10 (nsq K P F h10 z) y) ?_
  exact ⟨hy, Rr.refl _⟩

end LibCRealInv

#print axioms LibCRealInv.nn_ge
#print axioms LibCRealInv.ne_ge
#print axioms LibCRealInv.inv_le
#print axioms LibCRealInv.inv_close_one
#print axioms LibCRealInv.inv_close
#print axioms LibCRealInv.eqv_shift
#print axioms LibCRealInv.cauchy_shift
#print axioms LibCRealInv.cauchy_inv
#print axioms LibCRealInv.pos_inv
#print axioms LibCRealInv.apart_inv
#print axioms LibCRealInv.cx_inv
