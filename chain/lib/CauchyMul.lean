/-
  lib/CauchyMul.lean — T46 shared library, cycle 77: products of Cauchy sequences (sixth step towards the reals).

  over any ordered field (K, P, F) with 1 ≠ 0:
    abs_bound            ∃ B ≥ 0, |a| ≤ B                (case split by totality)
    fin_bound, bounded   Cauchy sequences are bounded
    nn_of_two            2x ≥ 0 ⇒ x ≥ 0
    close_mul            |x| ≤ A, |y| ≤ e ⇒ |xy| ≤ A e
    close_prod           |a| ≤ A, |d| ≤ B, |a−b| ≤ e', |c−d| ≤ e' ⇒ |ac − bd| ≤ A e' + B e'
    scale                e > 0, A, B ≥ 0 ⇒ ∃ e' > 0, A e' + B e' ≤ e
    cauchy_mul, eqv_mul  product preserves Cauchy and respects ≈
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchySeq

namespace LibCauchy
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem close_mono {e e' a b : R} (h : le K P e e') (hc : Close K P e a b) : Close K P e' a b :=
  ⟨le_trans K P hc.1 h, le_trans K P hc.2 h⟩

theorem le_add_nn (B : R) {C : R} (hC : P.nn C) : le K P B (K.add B C) := by
  unfold le; rw [show sub K (K.add B C) B = C by lib_ring]; exact hC

include F in
theorem abs_bound (a : R) : ∃ B, P.nn B ∧ Close K P B a K.zero := by
  cases F.total a with
  | inl ha =>
    refine ⟨a, ha, ?_, ?_⟩
    · unfold le; rw [show sub K a (sub K a K.zero) = K.zero by lib_ring]; exact P.nn_zero
    · unfold le; rw [show sub K a (sub K K.zero a) = K.add a a by lib_ring]; exact P.nn_add _ _ ha ha
  | inr ha =>
    refine ⟨K.neg a, ha, ?_, ?_⟩
    · unfold le; rw [show sub K (K.neg a) (sub K a K.zero) = K.add (K.neg a) (K.neg a) by lib_ring]
      exact P.nn_add _ _ ha ha
    · unfold le; rw [show sub K (K.neg a) (sub K K.zero a) = K.zero by lib_ring]; exact P.nn_zero

include F in
theorem fin_bound (s : Nat → R) : ∀ N, ∃ B, P.nn B ∧ ∀ n, n < N → Close K P B (s n) K.zero
  | 0 => ⟨K.zero, P.nn_zero, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨B, hB, hb⟩ := fin_bound s N
    obtain ⟨b, hb0, hbN⟩ := abs_bound K P F (s N)
    refine ⟨K.add B b, P.nn_add _ _ hB hb0, fun n hn => ?_⟩
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with
    | inl h => exact close_mono K P (le_add_nn K P B hb0) (hb n h)
    | inr h =>
      rw [h]
      have hl : le K P b (K.add B b) := by
        rw [show K.add B b = K.add b B by lib_ring]; exact le_add_nn K P b hB
      exact close_mono K P hl hbN

include F in
/-- **Cauchy sequences are bounded.** -/
theorem bounded (h10 : K.one ≠ K.zero) {s : Nat → R} (hs : Cauchy K P s) :
    ∃ B, P.nn B ∧ ∀ n, Close K P B (s n) K.zero := by
  obtain ⟨N, hN⟩ := hs K.one ⟨LibOF.nn_one K P, h10⟩
  obtain ⟨B1, hB1, hb1⟩ := fin_bound K P F s N
  obtain ⟨b, hb0, hbN⟩ := abs_bound K P F (s N)
  have n1 : P.nn (K.add K.one b) := P.nn_add _ _ (LibOF.nn_one K P) hb0
  refine ⟨K.add B1 (K.add K.one b), P.nn_add _ _ hB1 n1, fun n => ?_⟩
  cases Nat.lt_or_ge n N with
  | inl h => exact close_mono K P (le_add_nn K P B1 n1) (hb1 n h)
  | inr h =>
    have := close_tri K P (hN n N h (Nat.le_refl N)) hbN
    have hl : le K P (K.add K.one b) (K.add B1 (K.add K.one b)) := by
      rw [show K.add B1 (K.add K.one b) = K.add (K.add K.one b) B1 by lib_ring]
      exact le_add_nn K P _ hB1
    exact close_mono K P hl this

include F in
theorem nn_of_two (h10 : K.one ≠ K.zero) {x : R} (h : P.nn (K.add x x)) : P.nn x := by
  have h2 := two_ne K P F (e := K.one) ⟨LibOF.nn_one K P, h10⟩
  have n2 : P.nn (two K) := P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)
  have e : x = K.mul (F.inv (two K)) (K.add x x) := by
    calc x = K.mul x (K.mul (two K) (F.inv (two K))) := by rw [F.mul_inv _ h2]; lib_ring
      _ = K.mul (F.inv (two K)) (K.add x x) := by unfold two; lib_ring
  rw [e]; exact P.nn_mul _ _ (LibOF.nn_inv K P F _ n2 h2) h

include F in
theorem close_mul (h10 : K.one ≠ K.zero) {A e x y : R} (hx : Close K P A x K.zero) (hy : Close K P e y K.zero) :
    Close K P (K.mul A e) (K.mul x y) K.zero := by
  have a1 : P.nn (sub K A (sub K x K.zero)) := hx.1
  have a2 : P.nn (sub K A (sub K K.zero x)) := hx.2
  have b1 : P.nn (sub K e (sub K y K.zero)) := hy.1
  have b2 : P.nn (sub K e (sub K K.zero y)) := hy.2
  constructor
  · apply nn_of_two K P F h10
    rw [show K.add (sub K (K.mul A e) (sub K (K.mul x y) K.zero)) (sub K (K.mul A e) (sub K (K.mul x y) K.zero))
      = K.add (K.mul (sub K A (sub K x K.zero)) (sub K e (sub K K.zero y)))
          (K.mul (sub K A (sub K K.zero x)) (sub K e (sub K y K.zero))) by lib_ring]
    exact P.nn_add _ _ (P.nn_mul _ _ a1 b2) (P.nn_mul _ _ a2 b1)
  · apply nn_of_two K P F h10
    rw [show K.add (sub K (K.mul A e) (sub K K.zero (K.mul x y))) (sub K (K.mul A e) (sub K K.zero (K.mul x y)))
      = K.add (K.mul (sub K A (sub K x K.zero)) (sub K e (sub K y K.zero)))
          (K.mul (sub K A (sub K K.zero x)) (sub K e (sub K K.zero y))) by lib_ring]
    exact P.nn_add _ _ (P.nn_mul _ _ a1 b1) (P.nn_mul _ _ a2 b2)

theorem close_sub {e a b : R} (h : Close K P e a b) : Close K P e (sub K a b) K.zero := by
  constructor
  · rw [show sub K (sub K a b) K.zero = sub K a b by lib_ring]; exact h.1
  · rw [show sub K K.zero (sub K a b) = sub K b a by lib_ring]; exact h.2

theorem close_of_sub {e a b : R} (h : Close K P e (sub K a b) K.zero) : Close K P e a b := by
  constructor
  · rw [show sub K a b = sub K (sub K a b) K.zero by lib_ring]; exact h.1
  · rw [show sub K b a = sub K K.zero (sub K a b) by lib_ring]; exact h.2

include F in
theorem close_prod (h10 : K.one ≠ K.zero) {A B e' a b c d : R} (ha : Close K P A a K.zero) (hd : Close K P B d K.zero)
    (hab : Close K P e' a b) (hcd : Close K P e' c d) :
    Close K P (K.add (K.mul A e') (K.mul B e')) (K.mul a c) (K.mul b d) := by
  apply close_of_sub K P
  have := close_add K P (close_mul K P F h10 ha (close_sub K P hcd)) (close_mul K P F h10 hd (close_sub K P hab))
  rw [show K.add (K.mul a (sub K c d)) (K.mul d (sub K a b)) = sub K (K.mul a c) (K.mul b d) by lib_ring,
    show K.add K.zero K.zero = K.zero by lib_ring] at this
  exact this

include F in
theorem scale (h10 : K.one ≠ K.zero) {e A B : R} (he : PosE K P e) (hA : P.nn A) (hB : P.nn B) :
    ∃ e', PosE K P e' ∧ le K P (K.add (K.mul A e') (K.mul B e')) e := by
  obtain ⟨c, hc⟩ : ∃ c, c = K.add (K.add A B) K.one := ⟨_, rfl⟩
  have cnn : P.nn c := by rw [hc]; exact P.nn_add _ _ (P.nn_add _ _ hA hB) (LibOF.nn_one K P)
  have c0 : c ≠ K.zero := by
    intro h
    have hn : K.neg K.one = K.add A B := by
      calc K.neg K.one = K.add (K.add A B) (K.neg (K.add (K.add A B) K.one)) := by lib_ring
        _ = K.add (K.add A B) (K.neg c) := by rw [hc]
        _ = K.add (K.add A B) (K.neg K.zero) := by rw [h]
        _ = K.add A B := by lib_ring
    have n2 : P.nn (K.neg K.one) := by rw [hn]; exact P.nn_add _ _ hA hB
    exact h10 (F.antisymm K.one (LibOF.nn_one K P) n2)
  obtain ⟨e', he'⟩ : ∃ e', e' = K.mul e (F.inv c) := ⟨_, rfl⟩
  have hec : K.mul c e' = e := by
    rw [he', show K.mul c (K.mul e (F.inv c)) = K.mul e (K.mul c (F.inv c)) by lib_ring, F.mul_inv _ c0]; lib_ring
  have nn' : P.nn e' := by rw [he']; exact P.nn_mul _ _ he.1 (LibOF.nn_inv K P F _ cnn c0)
  refine ⟨e', ⟨nn', ?_⟩, ?_⟩
  · intro h; apply he.2; rw [← hec, h]; lib_ring
  · unfold le
    rw [show sub K e (K.add (K.mul A e') (K.mul B e')) = K.add (sub K e (K.mul c e')) e' by rw [hc]; lib_ring, hec,
      show K.add (sub K e e) e' = e' by lib_ring]
    exact nn'

def mulS (s t : Nat → R) : Nat → R := fun n => K.mul (s n) (t n)

include F in
/-- **Product preserves Cauchy.** -/
theorem cauchy_mul (h10 : K.one ≠ K.zero) {s t : Nat → R} (hs : Cauchy K P s) (ht : Cauchy K P t) :
    Cauchy K P (mulS K s t) := by
  intro e he
  obtain ⟨A, hA, bA⟩ := bounded K P F h10 hs
  obtain ⟨B, hB, bB⟩ := bounded K P F h10 ht
  obtain ⟨e', pe', le'⟩ := scale K P F h10 he hA hB
  obtain ⟨N1, h1⟩ := hs e' pe'
  obtain ⟨N2, h2⟩ := ht e' pe'
  exact ⟨N1 + N2, fun m n hm hn =>
    close_mono K P le' (close_prod K P F h10 (bA m) (bB n) (h1 m n (le_l hm) (le_l hn)) (h2 m n (le_r hm) (le_r hn)))⟩

include F in
/-- **Product respects ≈.** -/
theorem eqv_mul (h10 : K.one ≠ K.zero) {s s' t t' : Nat → R} (hs : Cauchy K P s) (ht' : Cauchy K P t')
    (es : Eqv K P s s') (et : Eqv K P t t') : Eqv K P (mulS K s t) (mulS K s' t') := by
  intro e he
  obtain ⟨A, hA, bA⟩ := bounded K P F h10 hs
  obtain ⟨B, hB, bB⟩ := bounded K P F h10 ht'
  obtain ⟨e', pe', le'⟩ := scale K P F h10 he hA hB
  obtain ⟨N1, h1⟩ := es e' pe'
  obtain ⟨N2, h2⟩ := et e' pe'
  exact ⟨N1 + N2, fun n hn =>
    close_mono K P le' (close_prod K P F h10 (bA n) (bB n) (h1 n (le_l hn)) (h2 n (le_r hn)))⟩

end LibCauchy

#print axioms LibCauchy.abs_bound
#print axioms LibCauchy.bounded
#print axioms LibCauchy.close_mul
#print axioms LibCauchy.scale
#print axioms LibCauchy.cauchy_mul
#print axioms LibCauchy.eqv_mul
