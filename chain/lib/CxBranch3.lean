/-
  lib/CxBranch3.lean — T46 shared library: the branch-tracking sequence of approximate square roots is Cauchy
  (G3080c4(iii)b). If f_n² approaches z_n and (z_n) is Cauchy (in squared norm), then W = branch f satisfies
  |W_m − W_n|⁴ ≤ 7776 η for m, n ≥ N, for every η > 0.
    nq_symm, tri2, tri3      |a − b|² = |b − a|²,  |A − C|² ≤ 2|A − B|² + 2|B − C|²,  three-step version (factor 3)
    sq_le_sum                X ≤ 2a + 2b ⇒ X² ≤ 8a² + 8b²
    stay                     big case: σ|W_{N+j} − W_N|² ≤ 9η for all j
    branch_cauchy            the statement above
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxBranch2
import lib.RingZ
import lib.LinComb
import lib.SConvRecip

namespace LibCxBranch3
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibIVTRoot LibCxBranch LibCxBranch2

section Helpers
variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

include P F in
/-- castN (n+1) ≠ 0 in an ordered field (local copy of LibExpBound.castN_ne, to keep the import closure small). -/
theorem castN_succ_ne (h10 : K.one ≠ K.zero) (n : Nat) : castN K (n + 1) ≠ K.zero := fun z => by
  have z' : K.add K.one (castN K n) = K.zero := z
  have q : K.neg (castN K n) = K.one := by lib_lc K [z'] [K.neg K.one]
  have hc0 : castN K n = K.zero :=
    F.antisymm _ (LibOF.nn_castN K P n) (by rw [q]; exact LibOF.nn_one K P)
  apply h10
  rw [hc0] at z'
  rw [show K.one = K.add K.one K.zero by lib_ring]
  exact z'

include F in
/-- c ≥ 0, c ≠ 0, c·d = k ≥ 0 ⇒ d ≥ 0 (local copy of LibPiBounds.nn_of_mul). -/
theorem nn_of_mul' {c d k : R} (hc : P.nn c) (h0 : c ≠ K.zero) (e : K.mul c d = k) (hk : P.nn k) : P.nn d := by
  have t : d = K.mul (F.inv c) k := by
    rw [← e]; lib_lc K [F.mul_inv c h0] [K.neg d]
  rw [t]; exact P.nn_mul _ _ (LibOF.nn_inv K P F c hc h0) hk

end Helpers

theorem nq_symm (a b : CQ) : nq (cs a b) = nq (cs b a) := by unfold nq cs sub; dsimp only; lib_ring

theorem nq_self (a : CQ) : nq (cs a a) = ratR.zero := by unfold nq cs sub; dsimp only; lib_ring

theorem tri2 (A B C : CQ) : le ratR ratPos (nq (cs A C)) (ratR.add (ratR.add (nq (cs A B)) (nq (cs A B))) (ratR.add (nq (cs B C)) (nq (cs B C)))) := by
  unfold le
  rw [show sub ratR (ratR.add (ratR.add (nq (cs A B)) (nq (cs A B))) (ratR.add (nq (cs B C)) (nq (cs B C)))) (nq (cs A C)) =
    nq (cs (cs A B) (cs B C)) by unfold nq cs sub; dsimp only; lib_ring]
  exact nq_nn _

theorem tri3 (A B C D : CQ) :
    le ratR ratPos (nq (cs A D)) (ratR.mul (castN ratR 3) (ratR.add (nq (cs A B)) (ratR.add (nq (cs B C)) (nq (cs C D))))) := by
  unfold le
  rw [show sub ratR (ratR.mul (castN ratR 3) (ratR.add (nq (cs A B)) (ratR.add (nq (cs B C)) (nq (cs C D))))) (nq (cs A D)) =
    ratR.add (nq (cs (cs A B) (cs B C))) (ratR.add (nq (cs (cs B C) (cs C D))) (nq (cs (cs A B) (cs C D)))) by
    unfold nq cs sub; dsimp only; lib_ring]
  exact ratPos.nn_add _ _ (nq_nn _) (ratPos.nn_add _ _ (nq_nn _) (nq_nn _))

theorem sq_le_sum {X a b : Q} (hX : ratPos.nn X) (h : le ratR ratPos X (ratR.add (ratR.add a a) (ratR.add b b))) :
    le ratR ratPos (ratR.mul X X) (ratR.add (ratR.mul (castN ratR 8) (ratR.mul a a)) (ratR.mul (castN ratR 8) (ratR.mul b b))) := by
  unfold le at h ⊢
  rw [show sub ratR (ratR.add (ratR.mul (castN ratR 8) (ratR.mul a a)) (ratR.mul (castN ratR 8) (ratR.mul b b))) (ratR.mul X X) =
    ratR.add (ratR.mul (castN ratR 4) (ratR.mul (sub ratR a b) (sub ratR a b)))
      (ratR.mul (sub ratR (ratR.add (ratR.add a a) (ratR.add b b)) X) (ratR.add (ratR.add (ratR.add a a) (ratR.add b b)) X)) by
    unfold sub; lib_ring]
  have hs : ratPos.nn (ratR.add (ratR.add (ratR.add a a) (ratR.add b b)) X) := by
    have t := ratPos.nn_add _ _ h (ratPos.nn_add _ _ hX hX)
    rw [show ratR.add (sub ratR (ratR.add (ratR.add a a) (ratR.add b b)) X) (ratR.add X X) =
      ratR.add (ratR.add (ratR.add a a) (ratR.add b b)) X by unfold sub; lib_ring] at t
    exact t
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 4) (ratPos.nn_sq _)) (ratPos.nn_mul _ _ h hs)

/-- Squares of the branch are the squares of f. -/
theorem sq_diff (f : Nat → CQ) (z : Nat → CQ) (m n : Nat) :
    le ratR ratPos (nq (cs (cm (branch f m) (branch f m)) (cm (branch f n) (branch f n))))
      (ratR.mul (castN ratR 3) (ratR.add (nq (cs (cm (f m) (f m)) (z m))) (ratR.add (nq (cs (z m) (z n))) (nq (cs (cm (f n) (f n)) (z n)))))) := by
  rw [branch_sq, branch_sq, nq_symm (cm (f n) (f n)) (z n)]
  exact tri3 _ _ _ _

/-- Big case: the branch stays near s = W_N. -/
theorem stay (f : Nat → CQ) (N : Nat) (η : Q) (he : PosE ratR ratPos η)
    (hW : ∀ j, le ratR ratPos (nq (cs (cm (branch f (N + j)) (branch f (N + j))) (cm (branch f N) (branch f N)))) η)
    (hL : le ratR ratPos (ratR.mul (castN ratR 9) η) (ratR.mul (castN ratR 4) (ratR.mul (nq (branch f N)) (nq (branch f N))))) :
    ∀ j, le ratR ratPos (ratR.mul (nq (cs (branch f (N + j)) (branch f N))) (nq (branch f N))) η
  | 0 => by
    show le ratR ratPos (ratR.mul (nq (cs (branch f N) (branch f N))) (nq (branch f N))) η
    rw [nq_self]; unfold le; rw [show sub ratR η (ratR.mul ratR.zero (nq (branch f N))) = η by unfold sub; lib_ring]; exact he.1
  | j + 1 => same_side _ _ _ η he (stay f N η he hW hL j) (hW (j + 1)) (branch_rule f (N + j)) hL

def z0 : CQ := (ratR.zero, ratR.zero)
theorem nq_sub0 (a : CQ) : nq (cs a z0) = nq a := by unfold nq cs z0 sub; dsimp only; lib_ring
theorem nq_0sub (a : CQ) : nq (cs z0 a) = nq a := by unfold nq cs z0 sub; dsimp only; lib_ring
theorem nq_sq (a : CQ) : nq (cm a a) = ratR.mul (nq a) (nq a) := nq_mul a a

theorem three_le {a b c η : Q} (ha : le ratR ratPos a η) (hb : le ratR ratPos b η) (hc : le ratR ratPos c η) :
    le ratR ratPos (ratR.mul (castN ratR 3) (ratR.add a (ratR.add b c))) (ratR.mul (castN ratR 9) η) := by
  unfold le at ha hb hc ⊢
  rw [show sub ratR (ratR.mul (castN ratR 9) η) (ratR.mul (castN ratR 3) (ratR.add a (ratR.add b c))) =
    ratR.mul (castN ratR 3) (ratR.add (sub ratR η a) (ratR.add (sub ratR η b) (sub ratR η c))) by unfold sub; lib_ring]
  exact ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 3) (ratPos.nn_add _ _ ha (ratPos.nn_add _ _ hb hc))

theorem posE_c (k : Nat) {η : Q} (he : PosE ratR ratPos η) : PosE ratR ratPos (ratR.mul (castN ratR (k + 1)) η) :=
  LibSConvRecip.posE_mul ratR ratPos ratOF ⟨LibOF.nn_castN ratR ratPos (k + 1), castN_succ_ne ratR ratPos ratOF LibRat.one_ne_zero k⟩ he

/-- **The branch-tracking sequence is Cauchy** (fourth power of the distance ≤ 7776 η). -/
theorem branch_cauchy (f z : Nat → CQ)
    (hf : ∀ η, PosE ratR ratPos η → ∃ N, ∀ n, N ≤ n → le ratR ratPos (nq (cs (cm (f n) (f n)) (z n))) η)
    (hz : ∀ η, PosE ratR ratPos η → ∃ N, ∀ m n, N ≤ m → N ≤ n → le ratR ratPos (nq (cs (z m) (z n))) η) :
    ∀ η, PosE ratR ratPos η → ∃ N, ∀ m n, N ≤ m → N ≤ n →
      le ratR ratPos (ratR.mul (nq (cs (branch f m) (branch f n))) (nq (cs (branch f m) (branch f n)))) (ratR.mul (castN ratR 7776) η) := by
  intro η he
  obtain ⟨N1, h1⟩ := hf η he
  obtain ⟨N2, h2⟩ := hz η he
  refine ⟨N1 + N2, ?_⟩
  have a1 : ∀ n, N1 + N2 ≤ n → le ratR ratPos (nq (cs (cm (f n) (f n)) (z n))) η :=
    fun n hn => h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
  have a2 : ∀ m n, N1 + N2 ≤ m → N1 + N2 ≤ n → le ratR ratPos (nq (cs (z m) (z n))) η :=
    fun m n hm hn => h2 m n (Nat.le_trans (Nat.le_add_left N2 N1) hm) (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  have dW : ∀ m n, N1 + N2 ≤ m → N1 + N2 ≤ n →
      le ratR ratPos (nq (cs (cm (branch f m) (branch f m)) (cm (branch f n) (branch f n)))) (ratR.mul (castN ratR 9) η) :=
    fun m n hm hn => le_trans ratR ratPos (sq_diff f z m n) (three_le (a1 m hm) (a2 m n hm hn) (a1 n hn))
  have hN : N1 + N2 ≤ N1 + N2 := Nat.le_refl _
  intro m n hm hn
  cases ratOF.total (sub ratR (nq (z (N1 + N2))) (ratR.mul (castN ratR 81) η)) with
  | inl big =>
    -- σ = |W_N|², 79 η ≤ 2σ²
    have t0 := tri2 (z (N1 + N2)) (cm (branch f (N1 + N2)) (branch f (N1 + N2))) z0
    rw [nq_sub0, nq_sub0, nq_sq, branch_sq f (N1 + N2), nq_symm (z (N1 + N2))] at t0
    have e0 := a1 _ hN
    have hs : le ratR ratPos (ratR.mul (castN ratR 79) η)
        (ratR.add (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2)))) (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2))))) := by
      have t0' := t0
      unfold le at t0' e0 ⊢
      rw [show sub ratR (ratR.add (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2)))) (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2)))))
          (ratR.mul (castN ratR 79) η) =
        ratR.add (sub ratR (nq (z (N1 + N2))) (ratR.mul (castN ratR 81) η))
          (ratR.add (sub ratR (ratR.add (ratR.add (nq (cs (cm (f (N1 + N2)) (f (N1 + N2))) (z (N1 + N2)))) (nq (cs (cm (f (N1 + N2)) (f (N1 + N2))) (z (N1 + N2)))))
              (ratR.add (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2)))) (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2)))))) (nq (z (N1 + N2))))
            (ratR.add (sub ratR η (nq (cs (cm (f (N1 + N2)) (f (N1 + N2))) (z (N1 + N2))))) (sub ratR η (nq (cs (cm (f (N1 + N2)) (f (N1 + N2))) (z (N1 + N2))))))) by
        unfold sub; lib_ringz]
      exact ratPos.nn_add _ _ big (ratPos.nn_add _ _ t0' (ratPos.nn_add _ _ e0 e0))
    have hL : le ratR ratPos (ratR.mul (castN ratR 9) (ratR.mul (castN ratR 9) η)) (ratR.mul (castN ratR 4) (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2))))) := by
      unfold le at hs ⊢
      rw [show sub ratR (ratR.mul (castN ratR 4) (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2))))) (ratR.mul (castN ratR 9) (ratR.mul (castN ratR 9) η)) =
        ratR.add (ratR.add (sub ratR (ratR.add (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2)))) (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2))))) (ratR.mul (castN ratR 79) η))
          (sub ratR (ratR.add (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2)))) (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2))))) (ratR.mul (castN ratR 79) η))) (ratR.mul (castN ratR 77) η) by
        unfold sub; lib_ringz]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hs hs) (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 77) he.1)
    have he' : PosE ratR ratPos (ratR.mul (castN ratR 9) η) := posE_c 8 he
    have st := stay f (N1 + N2) (ratR.mul (castN ratR 9) η) he' (fun j => dW (N1 + N2 + j) (N1 + N2) (Nat.le_add_right _ _) hN) hL
    obtain ⟨j, rfl⟩ := Nat.le.dest hm
    obtain ⟨k, rfl⟩ := Nat.le.dest hn
    have sa := st j
    have sb := st k
    have tX := tri2 (branch f (N1 + N2 + j)) (branch f (N1 + N2)) (branch f (N1 + N2 + k))
    rw [nq_symm (branch f (N1 + N2)) (branch f (N1 + N2 + k))] at tX
    have hσ := nq_nn (branch f (N1 + N2))
    have hX := nq_nn (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k)))
    unfold le at sa sb tX hs
    have hσX : ratPos.nn (sub ratR (ratR.mul (castN ratR 4) (ratR.mul (castN ratR 9) η)) (ratR.mul (nq (branch f (N1 + N2))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k)))))) := by
      rw [show sub ratR (ratR.mul (castN ratR 4) (ratR.mul (castN ratR 9) η)) (ratR.mul (nq (branch f (N1 + N2))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k))))) =
        ratR.add (ratR.mul (nq (branch f (N1 + N2))) (sub ratR (ratR.add (ratR.add (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2)))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2))))) (ratR.add (nq (cs (branch f (N1 + N2 + k)) (branch f (N1 + N2)))) (nq (cs (branch f (N1 + N2 + k)) (branch f (N1 + N2)))))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k))))))
          (ratR.add (ratR.add (sub ratR (ratR.mul (castN ratR 9) η) (ratR.mul (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2)))) (nq (branch f (N1 + N2))))) (sub ratR (ratR.mul (castN ratR 9) η) (ratR.mul (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2)))) (nq (branch f (N1 + N2))))))
            (ratR.add (sub ratR (ratR.mul (castN ratR 9) η) (ratR.mul (nq (cs (branch f (N1 + N2 + k)) (branch f (N1 + N2)))) (nq (branch f (N1 + N2))))) (sub ratR (ratR.mul (castN ratR 9) η) (ratR.mul (nq (cs (branch f (N1 + N2 + k)) (branch f (N1 + N2)))) (nq (branch f (N1 + N2))))))) by unfold sub; lib_ringz]
      exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ hσ tX) (ratPos.nn_add _ _ (ratPos.nn_add _ _ sa sa) (ratPos.nn_add _ _ sb sb))
    have hp : ratPos.nn (ratR.add (ratR.mul (castN ratR 4) (ratR.mul (castN ratR 9) η)) (ratR.mul (nq (branch f (N1 + N2))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k)))))) :=
      ratPos.nn_add _ _ (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 4) he'.1) (ratPos.nn_mul _ _ hσ hX)
    have hc := posE_c 78 he
    have e : ratR.mul (ratR.mul (castN ratR (78 + 1)) η) (sub ratR (ratR.mul (castN ratR 7776) η) (ratR.mul (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k)))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k)))))) =
        ratR.add (ratR.mul (ratR.mul (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k)))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k))))) (sub ratR (ratR.add (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2)))) (ratR.mul (nq (branch f (N1 + N2))) (nq (branch f (N1 + N2))))) (ratR.mul (castN ratR 79) η)))
          (ratR.add (ratR.mul (castN ratR 2) (ratR.mul (sub ratR (ratR.mul (castN ratR 4) (ratR.mul (castN ratR 9) η)) (ratR.mul (nq (branch f (N1 + N2))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k))))))
            (ratR.add (ratR.mul (castN ratR 4) (ratR.mul (castN ratR 9) η)) (ratR.mul (nq (branch f (N1 + N2))) (nq (cs (branch f (N1 + N2 + j)) (branch f (N1 + N2 + k))))))))
          (ratR.mul (castN ratR 611712) (ratR.mul η η))) := by
      unfold sub; lib_ringz
    refine nn_of_mul' ratR ratPos ratOF hc.1 hc.2 e (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq _) hs)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 2) (ratPos.nn_mul _ _ hσX hp))
        (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 611712) (ratPos.nn_sq η))))
  | inr small =>
    rw [show ratR.neg (sub ratR (nq (z (N1 + N2))) (ratR.mul (castN ratR 81) η)) = sub ratR (ratR.mul (castN ratR 81) η) (nq (z (N1 + N2))) by unfold sub; lib_ringz] at small
    have wb : ∀ n, N1 + N2 ≤ n → le ratR ratPos (ratR.mul (nq (branch f n)) (nq (branch f n))) (ratR.mul (castN ratR 249) η) := by
      intro n hn
      have t := tri3 (cm (f n) (f n)) (z n) (z (N1 + N2)) z0
      rw [nq_sub0, nq_sub0, show nq (cm (f n) (f n)) = ratR.mul (nq (branch f n)) (nq (branch f n)) by rw [← branch_sq f n, nq_sq]] at t
      have c1 := a1 n hn
      have c2 := a2 n (N1 + N2) hn hN
      unfold le at t c1 c2 ⊢
      rw [show sub ratR (ratR.mul (castN ratR 249) η) (ratR.mul (nq (branch f n)) (nq (branch f n))) =
        ratR.add (sub ratR (ratR.mul (castN ratR 3) (ratR.add (nq (cs (cm (f n) (f n)) (z n))) (ratR.add (nq (cs (z n) (z (N1 + N2)))) (nq (z (N1 + N2))))))
            (ratR.mul (nq (branch f n)) (nq (branch f n))))
          (ratR.mul (castN ratR 3) (ratR.add (sub ratR η (nq (cs (cm (f n) (f n)) (z n))))
            (ratR.add (sub ratR η (nq (cs (z n) (z (N1 + N2))))) (sub ratR (ratR.mul (castN ratR 81) η) (nq (z (N1 + N2))))))) by
        unfold sub; lib_ringz]
      exact ratPos.nn_add _ _ t (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 3) (ratPos.nn_add _ _ c1 (ratPos.nn_add _ _ c2 small)))
    have tX := tri2 (branch f m) z0 (branch f n)
    rw [nq_sub0, nq_0sub] at tX
    have q := sq_le_sum (nq_nn _) tX
    have wm := wb m hm
    have wn := wb n hn
    unfold le at q wm wn ⊢
    rw [show sub ratR (ratR.mul (castN ratR 7776) η) (ratR.mul (nq (cs (branch f m) (branch f n))) (nq (cs (branch f m) (branch f n)))) =
      ratR.add (sub ratR (ratR.add (ratR.mul (castN ratR 8) (ratR.mul (nq (branch f m)) (nq (branch f m)))) (ratR.mul (castN ratR 8) (ratR.mul (nq (branch f n)) (nq (branch f n)))))
          (ratR.mul (nq (cs (branch f m) (branch f n))) (nq (cs (branch f m) (branch f n)))))
        (ratR.add (ratR.mul (castN ratR 8) (sub ratR (ratR.mul (castN ratR 249) η) (ratR.mul (nq (branch f m)) (nq (branch f m)))))
          (ratR.add (ratR.mul (castN ratR 8) (sub ratR (ratR.mul (castN ratR 249) η) (ratR.mul (nq (branch f n)) (nq (branch f n)))))
            (ratR.mul (castN ratR 3792) η))) by unfold sub; lib_ringz]
    exact ratPos.nn_add _ _ q (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 8) wm)
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 8) wn) (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 3792) he.1)))

end LibCxBranch3

#print axioms LibCxBranch3.nq_symm
#print axioms LibCxBranch3.nq_self
#print axioms LibCxBranch3.tri2
#print axioms LibCxBranch3.tri3
#print axioms LibCxBranch3.sq_le_sum
#print axioms LibCxBranch3.sq_diff
#print axioms LibCxBranch3.stay
#print axioms LibCxBranch3.nq_sub0
#print axioms LibCxBranch3.nq_0sub
#print axioms LibCxBranch3.nq_sq
#print axioms LibCxBranch3.three_le
#print axioms LibCxBranch3.posE_c
#print axioms LibCxBranch3.branch_cauchy
#print axioms LibCxBranch3.castN_succ_ne
#print axioms LibCxBranch3.nn_of_mul'
