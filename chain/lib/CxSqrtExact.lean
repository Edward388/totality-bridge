/-
  lib/CxSqrtExact.lean — T46 shared library: **every complex number over the Cauchy reals of ℚ has a square root**,
  given as a function (G3080c4 done). cxSqrt z is the limit of the branch-tracking sequence W = branch f,
  f_n = rational approximate square root of z_n (lib/CxRatSqrt, CxBranch).
    sq_close                 t² ≤ e², e ≥ 0 ⇒ |t| ≤ e
    fst_le, snd_le           (s.1)², (s.2)² ≤ |s|²
    zz_cauchy                the rational terms (a_n, b_n) are Cauchy in squared norm
    w_cauchy1, w_cauchy2     the coordinates of W are Cauchy
    cxSqrt                   the square root, as data
    cx_sqrt_sq               cxSqrt z · cxSqrt z ≈ z
    cx_sqrt                  ∃ w, w · w ≈ z
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxRatErr2
import lib.CxReal
import lib.CauchyMul

namespace LibCxSqrtExact
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibSqrtSeq LibIVTRoot LibCxRatSqrt LibCxBranch LibCxBranch3
  LibCxRatErr LibCxRatErr2 LibCReal LibCxReal

theorem sq_close {t e : Q} (he : ratPos.nn e) (h : le ratR ratPos (ratR.mul t t) (ratR.mul e e)) :
    le ratR ratPos t e ∧ le ratR ratPos (ratR.neg t) e :=
  ⟨LibSqLe.le_of_sq_le ratR ratPos ratOF he h,
   LibSqLe.le_of_sq_le ratR ratPos ratOF he (by rw [show ratR.mul (ratR.neg t) (ratR.neg t) = ratR.mul t t by lib_ring]; exact h)⟩

theorem close_of_sq {x y e : Q} (he : ratPos.nn e) (h : le ratR ratPos (ratR.mul (sub ratR x y) (sub ratR x y)) (ratR.mul e e)) :
    Close ratR ratPos e x y := by
  obtain ⟨h1, h2⟩ := sq_close he h
  refine ⟨h1, ?_⟩
  rw [show sub ratR y x = ratR.neg (sub ratR x y) by unfold sub; lib_ring]; exact h2

theorem fst_le (s : CQ) : le ratR ratPos (ratR.mul s.1 s.1) (nq s) := by
  unfold le nq; rw [show sub ratR (ratR.add (ratR.mul s.1 s.1) (ratR.mul s.2 s.2)) (ratR.mul s.1 s.1) = ratR.mul s.2 s.2 by
    unfold sub; lib_ring]; exact ratPos.nn_sq _

theorem snd_le (s : CQ) : le ratR ratPos (ratR.mul s.2 s.2) (nq s) := by
  unfold le nq; rw [show sub ratR (ratR.add (ratR.mul s.1 s.1) (ratR.mul s.2 s.2)) (ratR.mul s.2 s.2) = ratR.mul s.1 s.1 by
    unfold sub; lib_ring]; exact ratPos.nn_sq _

theorem fst_le' (a b : CQ) : le ratR ratPos (ratR.mul (sub ratR a.1 b.1) (sub ratR a.1 b.1)) (nq (cs a b)) := fst_le (cs a b)
theorem snd_le' (a b : CQ) : le ratR ratPos (ratR.mul (sub ratR a.2 b.2) (sub ratR a.2 b.2)) (nq (cs a b)) := snd_le (cs a b)

theorem sq_le_self {d : Q} (h0 : ratPos.nn d) (h1 : le ratR ratPos d ratR.one) : le ratR ratPos (ratR.mul d d) d := by
  unfold le at h1 ⊢
  rw [show sub ratR d (ratR.mul d d) = ratR.mul d (sub ratR ratR.one d) by unfold sub; lib_ring]
  exact ratPos.nn_mul _ _ h0 h1

/-- The rational terms of z. -/
def zz (z : Cx ratR ratPos) (n : Nat) : CQ := (z.1.1 n, z.2.1 n)
/-- The rational approximate square roots. -/
def fz (z : Cx ratR ratPos) (n : Nat) : CQ := ww (z.1.1 n) (z.2.1 n) n

theorem zz_cauchy (z : Cx ratR ratPos) :
    ∀ η, PosE ratR ratPos η → ∃ N, ∀ m n, N ≤ m → N ≤ n → le ratR ratPos (nq (cs (zz z m) (zz z n))) η := by
  intro η he
  obtain ⟨k, hk⟩ := pw_small ratR ratPos ratOF LibRat.one_ne_zero LibRatArch.rat_arch (castN ratR 2) (LibOF.nn_castN ratR ratPos 2) he
  have h2 := hk k (Nat.le_refl k)
  obtain ⟨Na, ha⟩ := z.1.2 (hp k) (hp_pos k)
  obtain ⟨Nb, hb⟩ := z.2.2 (hp k) (hp_pos k)
  refine ⟨Na + Nb, fun m n hm hn => ?_⟩
  have ca := ha m n (Nat.le_trans (Nat.le_add_right Na Nb) hm) (Nat.le_trans (Nat.le_add_right Na Nb) hn)
  have cb := hb m n (Nat.le_trans (Nat.le_add_left Nb Na) hm) (Nat.le_trans (Nat.le_add_left Nb Na) hn)
  have sa := sq_of_close ca.1 (by rw [show ratR.neg (sub ratR (z.1.1 m) (z.1.1 n)) = sub ratR (z.1.1 n) (z.1.1 m) by unfold sub; lib_ring]; exact ca.2)
  have sb := sq_of_close cb.1 (by rw [show ratR.neg (sub ratR (z.2.1 m) (z.2.1 n)) = sub ratR (z.2.1 n) (z.2.1 m) by unfold sub; lib_ring]; exact cb.2)
  have dd := sq_le_self (hp_pos k).1 (hp_le_one k)
  refine le_trans ratR ratPos (add_le2 (le_trans ratR ratPos sa dd) (le_trans ratR ratPos sb dd)) ?_
  refine le_trans ratR ratPos ?_ h2
  unfold le; rw [show sub ratR (ratR.mul (castN ratR 2) (hp k)) (ratR.add (hp k) (hp k)) = ratR.zero by unfold sub; lib_ring]
  exact ratPos.nn_zero

theorem bound (z : Cx ratR ratPos) : ∃ B, ratPos.nn B ∧ (∀ n, Close ratR ratPos B (z.1.1 n) ratR.zero) ∧
    (∀ n, Close ratR ratPos B (z.2.1 n) ratR.zero) := by
  obtain ⟨Ba, hBa, ha⟩ := bounded ratR ratPos ratOF LibRat.one_ne_zero z.1.2
  obtain ⟨Bb, hBb, hb⟩ := bounded ratR ratPos ratOF LibRat.one_ne_zero z.2.2
  have l1 : le ratR ratPos Ba (ratR.add Ba Bb) := by
    unfold le; rw [show sub ratR (ratR.add Ba Bb) Ba = Bb by unfold sub; lib_ring]; exact hBb
  have l2 : le ratR ratPos Bb (ratR.add Ba Bb) := by
    unfold le; rw [show sub ratR (ratR.add Ba Bb) Bb = Ba by unfold sub; lib_ring]; exact hBa
  exact ⟨ratR.add Ba Bb, ratPos.nn_add _ _ hBa hBb, fun n => close_mono ratR ratPos l1 (ha n), fun n => close_mono ratR ratPos l2 (hb n)⟩

theorem fz_err (z : Cx ratR ratPos) :
    ∀ η, PosE ratR ratPos η → ∃ N, ∀ n, N ≤ n → le ratR ratPos (nq (cs (cm (fz z n) (fz z n)) (zz z n))) η := by
  obtain ⟨B, hB, ha, hb⟩ := bound z
  exact err_small (fun n => z.1.1 n) (fun n => z.2.1 n) B hB ha hb

/-- Squared-norm Cauchy bound turned into closeness of the coordinates. -/
theorem w_close (z : Cx ratR ratPos) :
    ∀ e, PosE ratR ratPos e → ∃ N, ∀ m n, N ≤ m → N ≤ n →
      Close ratR ratPos e (branch (fz z) m).1 (branch (fz z) n).1 ∧ Close ratR ratPos e (branch (fz z) m).2 (branch (fz z) n).2 := by
  intro e he
  have e2 := LibSConvRecip.posE_mul ratR ratPos ratOF he he
  have e4 := LibSConvRecip.posE_mul ratR ratPos ratOF e2 e2
  obtain ⟨k, hk⟩ := pw_small ratR ratPos ratOF LibRat.one_ne_zero LibRatArch.rat_arch (castN ratR 7776) (LibOF.nn_castN ratR ratPos 7776) e4
  obtain ⟨N, hN⟩ := branch_cauchy (fz z) (zz z) (fz_err z) (zz_cauchy z) (hp k) (hp_pos k)
  refine ⟨N, fun m n hm hn => ?_⟩
  have h1 : le ratR ratPos (ratR.mul (nq (cs (branch (fz z) m) (branch (fz z) n))) (nq (cs (branch (fz z) m) (branch (fz z) n))))
      (ratR.mul (castN ratR 7776) (hp k)) := hN m n hm hn
  have h2 : le ratR ratPos (ratR.mul (castN ratR 7776) (hp k)) (ratR.mul (ratR.mul e e) (ratR.mul e e)) := hk k (Nat.le_refl k)
  have q := le_trans ratR ratPos h1 h2
  have q2 : le ratR ratPos (nq (cs (branch (fz z) m) (branch (fz z) n))) (ratR.mul e e) := LibSqLe.le_of_sq_le ratR ratPos ratOF e2.1 q
  exact ⟨close_of_sq he.1 (le_trans ratR ratPos (fst_le' (branch (fz z) m) (branch (fz z) n)) q2),
    close_of_sq he.1 (le_trans ratR ratPos (snd_le' (branch (fz z) m) (branch (fz z) n)) q2)⟩

/-- **The square root as data.** -/
def cxSqrt (z : Cx ratR ratPos) : Cx ratR ratPos :=
  (⟨fun n => (branch (fz z) n).1, fun e he => by
      obtain ⟨N, h⟩ := w_close z e he; exact ⟨N, fun m n hm hn => (h m n hm hn).1⟩⟩,
   ⟨fun n => (branch (fz z) n).2, fun e he => by
      obtain ⟨N, h⟩ := w_close z e he; exact ⟨N, fun m n hm hn => (h m n hm hn).2⟩⟩)

/-- **cxSqrt z · cxSqrt z ≈ z.** -/
theorem cx_sqrt_sq (z : Cx ratR ratPos) : complexQ.eqv (complexQ.mul (cxSqrt z) (cxSqrt z)) z := by
  have key : ∀ e, PosE ratR ratPos e → ∃ N, ∀ n, N ≤ n →
      Close ratR ratPos e (cm (branch (fz z) n) (branch (fz z) n)).1 (z.1.1 n) ∧
      Close ratR ratPos e (cm (branch (fz z) n) (branch (fz z) n)).2 (z.2.1 n) := by
    intro e he
    have e2 := LibSConvRecip.posE_mul ratR ratPos ratOF he he
    obtain ⟨N, hN⟩ := fz_err z _ e2
    refine ⟨N, fun n hn => ?_⟩
    have q := hN n hn
    rw [← branch_sq (fz z) n] at q
    exact ⟨close_of_sq he.1 (le_trans ratR ratPos (fst_le' (cm (branch (fz z) n) (branch (fz z) n)) (zz z n)) q),
      close_of_sq he.1 (le_trans ratR ratPos (snd_le' (cm (branch (fz z) n) (branch (fz z) n)) (zz z n)) q)⟩
  refine ⟨fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨N, h⟩ := key e he; exact ⟨N, fun n hn => (h n hn).1⟩
  · obtain ⟨N, h⟩ := key e he; exact ⟨N, fun n hn => (h n hn).2⟩

/-- **Every complex number has a square root.** -/
theorem cx_sqrt (z : Cx ratR ratPos) : ∃ w : Cx ratR ratPos, complexQ.eqv (complexQ.mul w w) z := ⟨cxSqrt z, cx_sqrt_sq z⟩

end LibCxSqrtExact

#print axioms LibCxSqrtExact.sq_close
#print axioms LibCxSqrtExact.close_of_sq
#print axioms LibCxSqrtExact.fst_le
#print axioms LibCxSqrtExact.snd_le
#print axioms LibCxSqrtExact.fst_le'
#print axioms LibCxSqrtExact.snd_le'
#print axioms LibCxSqrtExact.sq_le_self
#print axioms LibCxSqrtExact.zz_cauchy
#print axioms LibCxSqrtExact.bound
#print axioms LibCxSqrtExact.fz_err
#print axioms LibCxSqrtExact.w_close
#print axioms LibCxSqrtExact.cxSqrt
#print axioms LibCxSqrtExact.cx_sqrt_sq
#print axioms LibCxSqrtExact.cx_sqrt
