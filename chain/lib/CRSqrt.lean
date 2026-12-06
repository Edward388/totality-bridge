/-
  lib/CRSqrt.lean — T46 shared library: square roots of nonnegative Cauchy reals (native version of
  totality-bridge `Bridge.sqrt_exists`, BRIDGE_STATUS order 1; G3080b3).

    posQ_side, posQ_lip        max(·, 0) is 1-Lipschitz
    posQ_le, mul_mono          bounds used for the gap
    gap_small                  gap p n ≤ D (1/2)^n for 0 ≤ p ≤ B (D = 2 (1 + B)²)
    sqS x n                    the diagonal sqLo (max(x_n, 0)) n
    sq_cauchy                  sqS x is Cauchy
    cr_sqrt                    NonNeg x ⇒ ∃ y, NonNeg y ∧ y · y ≈ x

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqrtLip
import lib.CRealOrd

namespace LibCRSqrt
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibRat LibSqrtSeq LibSqrtLip LibIVTRoot LibCRealOrd

section Gen
variable {R : Type} (K : CRing R) (P : Pos K)

theorem id_tf (t x y : R) : sub K t (sub K x K.zero) = K.add (sub K t (sub K x y)) (K.neg y) := by
  unfold sub; lib_ring
theorem id_ft (t y : R) : sub K t (sub K K.zero y) = K.add t y := by unfold sub; lib_ring
theorem id_ff (t : R) : sub K t (sub K K.zero K.zero) = t := by unfold sub; lib_ring
theorem id_le0 (B x : R) : sub K B K.zero = K.add (sub K B (sub K x K.zero)) (sub K x K.zero) := by
  unfold sub; lib_ring
theorem id_le1 (B x : R) : sub K B x = sub K B (sub K x K.zero) := by unfold sub; lib_ring

/-- 0 ≤ a ≤ A, 0 ≤ b ≤ B ⇒ a b ≤ A B. -/
theorem mul_mono {a A b B : R} (ha : P.nn a) (hb : P.nn b) (hA : le K P a A) (hB : le K P b B) :
    le K P (K.mul a b) (K.mul A B) := by
  have hA' : P.nn A := by
    have := P.nn_add _ _ ha hA
    rw [show K.add a (sub K A a) = A by unfold sub; lib_ring] at this; exact this
  unfold le
  rw [show sub K (K.mul A B) (K.mul a b) = K.add (K.mul A (sub K B b)) (K.mul b (sub K A a)) by unfold sub; lib_ring]
  exact P.nn_add _ _ (P.nn_mul _ _ hA' hB) (P.nn_mul _ _ hb hA)

theorem id_sum (h a b : R) : sub K (K.add h h) (K.add a b) = K.add (sub K h a) (sub K h b) := by
  unfold sub; lib_ring

theorem id_up (h x l p : R) :
    sub K (K.add h h) (sub K (K.mul l l) x) = K.add (sub K p (K.mul l l)) (K.add (sub K h (sub K p x)) h) := by
  unfold sub; lib_ring

theorem id_dn (h x l p g : R) :
    sub K (K.add h h) (sub K x (K.mul l l)) =
      K.add (sub K p x) (K.add (sub K g p) (K.add (sub K h (sub K g (K.mul l l))) h)) := by
  unfold sub; lib_ring

theorem id_D (T w : R) : K.mul (K.add T T) (K.mul T w) = K.mul (K.mul (K.add T T) T) w := by lib_ring

end Gen

/-- One side of the Lipschitz bound for max(·, 0). -/
theorem posQ_side (x y t : Q) (ht : ratPos.nn t) (h : le ratR ratPos (sub ratR x y) t) :
    le ratR ratPos (sub ratR (posQ x) (posQ y)) t := by
  unfold posQ
  cases hx : sgnQ x with
  | true =>
    cases hy : sgnQ y with
    | true => exact h
    | false =>
      show ratPos.nn (sub ratR t (sub ratR x ratR.zero))
      rw [id_tf ratR t x y]; exact ratPos.nn_add _ _ h (sgnQ_f y hy)
  | false =>
    cases hy : sgnQ y with
    | true =>
      show ratPos.nn (sub ratR t (sub ratR ratR.zero y))
      rw [id_ft]; exact ratPos.nn_add _ _ ht (sgnQ_t y hy)
    | false =>
      show ratPos.nn (sub ratR t (sub ratR ratR.zero ratR.zero))
      rw [id_ff]; exact ht

theorem posQ_lip (x y t : Q) (ht : ratPos.nn t) (h : Close ratR ratPos t x y) :
    Close ratR ratPos t (posQ x) (posQ y) :=
  ⟨posQ_side x y t ht h.1, posQ_side y x t ht h.2⟩

/-- |x| ≤ B ⇒ max(x, 0) ≤ B. -/
theorem posQ_le (x B : Q) (hB : ratPos.nn B) (h : Close ratR ratPos B x ratR.zero) : le ratR ratPos (posQ x) B := by
  unfold posQ
  cases hx : sgnQ x with
  | true => show ratPos.nn (sub ratR B x); rw [id_le1]; exact h.1
  | false =>
    show ratPos.nn (sub ratR B ratR.zero)
    rw [show sub ratR B ratR.zero = B by unfold sub; lib_ring]; exact hB

/-- The bound constant: 2 (1 + B) (1 + B). -/
def dC (B : Q) : Q := ratR.mul (ratR.add (top B) (top B)) (top B)

theorem gap_small (p B : Q) (hp : ratPos.nn p) (_hB : ratPos.nn B) (hpB : le ratR ratPos p B) (n : Nat) :
    le ratR ratPos (gap p n) (ratR.mul (dC B) (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n)) := by
  have g := gap_le p hp n
  have hw := LibGeomCauchy.pw_nn ratR ratPos (hv_nn ratR ratPos ratOF LibRat.one_ne_zero) n
  have ht : ratPos.nn (top p) := ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) hp
  have htT : le ratR ratPos (top p) (top B) := by
    unfold le top
    rw [show sub ratR (ratR.add ratR.one B) (ratR.add ratR.one p) = sub ratR B p by unfold sub; lib_ring]; exact hpB
  have h2 : le ratR ratPos (ratR.add (top p) (top p)) (ratR.add (top B) (top B)) := le_add2 ratR ratPos htT htT
  have h3 : le ratR ratPos (ratR.mul (top p) (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n))
      (ratR.mul (top B) (LibGeomCauchy.pw ratR (hv ratR ratPos ratOF) n)) :=
    mul_mono ratR ratPos ht hw htT (le_refl ratR ratPos _)
  have h4 := mul_mono ratR ratPos (ratPos.nn_add _ _ ht ht) (ratPos.nn_mul _ _ ht hw) h2 h3
  unfold dC; rw [← id_D]
  exact le_trans ratR ratPos g h4

theorem dC_nn (B : Q) (hB : ratPos.nn B) : ratPos.nn (dC B) := by
  have ht : ratPos.nn (top B) := ratPos.nn_add _ _ (LibOF.nn_one ratR ratPos) hB
  exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ ht ht) ht

/-- The diagonal sequence. -/
def sqS (x : CR ratR ratPos) (n : Nat) : Q := sqLo (posQ (x.1 n)) n

theorem pos_bound (x : CR ratR ratPos) {B : Q} (hB : ratPos.nn B)
    (hbd : ∀ n, Close ratR ratPos B (x.1 n) ratR.zero) (n : Nat) : le ratR ratPos (posQ (x.1 n)) B :=
  posQ_le _ B hB (hbd n)

/-- **The diagonal is Cauchy.** -/
theorem sq_cauchy (x : CR ratR ratPos) : Cauchy ratR ratPos (sqS x) := by
  intro e he
  obtain ⟨B, hB, hbd⟩ := LibCauchy.bounded ratR ratPos ratOF LibRat.one_ne_zero x.2
  have hee : PosE ratR ratPos (ratR.mul e e) :=
    ⟨ratPos.nn_sq e, LibCRealOrd.mul_ne_zero' ratR ratPos ratOF he.2 he.2⟩
  have hh := half_pos ratR ratPos ratOF hee
  obtain ⟨N1, hN1⟩ := x.2 _ hh
  obtain ⟨N2, hN2⟩ := pw_small ratR ratPos ratOF LibRat.one_ne_zero LibRatArch.rat_arch (dC B) (dC_nn B hB) hh
  refine ⟨N1 + N2, fun m n hm hn => ?_⟩
  have pl := posQ_lip _ _ _ hh.1 (hN1 m n (le_l hm) (le_l hn))
  have pm := posQ_nn (x.1 m)
  have pn := posQ_nn (x.1 n)
  have gn := le_trans ratR ratPos (gap_small _ B pn hB (pos_bound x hB hbd n) n) (hN2 n (le_r hn))
  have gm := le_trans ratR ratPos (gap_small _ B pm hB (pos_bound x hB hbd m) m) (hN2 m (le_r hm))
  have s1 := le_add2 ratR ratPos pl.1 gn
  have s2 := le_add2 ratR ratPos pl.2 gm
  rw [half_add ratR ratPos ratOF hee] at s1 s2
  exact lo_close _ _ pm pn m n e he.1 s1 s2

/-- **Square roots of nonnegative Cauchy reals.** -/
theorem cr_sqrt (x : CR ratR ratPos) (hx : NonNeg ratR ratPos x) :
    ∃ y : CR ratR ratPos, NonNeg ratR ratPos y ∧ realQ.eqv (realQ.mul y y) x := by
  let y : CR ratR ratPos := ⟨sqS x, sq_cauchy x⟩
  refine ⟨y, fun e he => ⟨0, fun n _ => ?_⟩, ?_⟩
  · obtain ⟨i1, _⟩ := sq_bracket (posQ (x.1 n)) (posQ_nn _) n
    have hl : ratPos.nn (sqS x n) := by
      have := i1; unfold le at this
      rw [show sub ratR (sqLo (posQ (x.1 n)) n) ratR.zero = sqLo (posQ (x.1 n)) n by unfold sub; lib_ring] at this
      exact this
    unfold le
    rw [show sub ratR (y.1 n) (ratR.neg e) = ratR.add (sqS x n) e by show sub ratR (sqS x n) _ = _; unfold sub; lib_ring]
    exact ratPos.nn_add _ _ hl he.1
  · intro e he
    obtain ⟨B, hB, hbd⟩ := LibCauchy.bounded ratR ratPos ratOF LibRat.one_ne_zero x.2
    have hh := half_pos ratR ratPos ratOF he
    obtain ⟨N1, hN1⟩ := hx _ hh
    obtain ⟨N2, hN2⟩ := pw_small ratR ratPos ratOF LibRat.one_ne_zero LibRatArch.rat_arch (dC B) (dC_nn B hB) hh
    refine ⟨N1 + N2, fun n hn => ?_⟩
    have pn := posQ_nn (x.1 n)
    obtain ⟨_, _, _, lo2, hi2, _⟩ := sq_bracket (posQ (x.1 n)) pn n
    have pc := posQ_close (x.1 n) _ hh.1 (hN1 n (le_l hn))
    have pg := posQ_ge (x.1 n)
    have gn := le_trans ratR ratPos (gap_small _ B pn hB (pos_bound x hB hbd n) n) (hN2 n (le_r hn))
    have he2 : e = ratR.add (half ratR ratPos ratOF e) (half ratR ratPos ratOF e) := (half_add ratR ratPos ratOF he).symm
    show Close ratR ratPos e (ratR.mul (sqS x n) (sqS x n)) (x.1 n)
    constructor
    · unfold le; rw [he2, id_up ratR _ _ _ (posQ (x.1 n))]
      exact ratPos.nn_add _ _ lo2 (ratPos.nn_add _ _ pc hh.1)
    · unfold le; rw [he2, id_dn ratR _ _ _ (posQ (x.1 n)) (ratR.mul (sqHi (posQ (x.1 n)) n) (sqHi (posQ (x.1 n)) n))]
      exact ratPos.nn_add _ _ pg (ratPos.nn_add _ _ hi2 (ratPos.nn_add _ _ gn hh.1))

end LibCRSqrt

#print axioms LibCRSqrt.id_tf
#print axioms LibCRSqrt.id_ft
#print axioms LibCRSqrt.id_ff
#print axioms LibCRSqrt.id_le0
#print axioms LibCRSqrt.id_le1
#print axioms LibCRSqrt.mul_mono
#print axioms LibCRSqrt.id_sum
#print axioms LibCRSqrt.id_up
#print axioms LibCRSqrt.id_dn
#print axioms LibCRSqrt.id_D
#print axioms LibCRSqrt.posQ_side
#print axioms LibCRSqrt.posQ_lip
#print axioms LibCRSqrt.posQ_le
#print axioms LibCRSqrt.gap_small
#print axioms LibCRSqrt.dC_nn
#print axioms LibCRSqrt.pos_bound
#print axioms LibCRSqrt.sq_cauchy
#print axioms LibCRSqrt.cr_sqrt
