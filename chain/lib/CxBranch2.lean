/-
  lib/CxBranch2.lean — T46 shared library: a rational complex W with W² close to s² lies near s or near −s,
  and the branch rule keeps it on the same side once |s|² is large (G3080c4(iii), algebraic part).
    near_one        |W² − s²|² ≤ η, σ = |s|² ⇒ σ|W − s|² ≤ η ∨ σ|W + s|² ≤ η
    same_side       σ|P − s|² ≤ η, |W² − s²|² ≤ η, |W − P|² ≤ |W + P|², 9η ≤ 4σ², η > 0 ⇒ σ|W − s|² ≤ η
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxBranch

namespace LibCxBranch2
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibIVTRoot LibCxBranch

theorem near_one (W s : CQ) (η : Q) (h : le ratR ratPos (nq (cs (cm W W) (cm s s))) η) :
    le ratR ratPos (ratR.mul (nq (cs W s)) (nq s)) η ∨ le ratR ratPos (ratR.mul (nq (ca W s)) (nq s)) η := by
  have hAB : nq (cs (cm W W) (cm s s)) = ratR.mul (nq (cs W s)) (nq (ca W s)) := by rw [← diff_sq, nq_mul]
  rw [hAB] at h
  unfold le at h
  have pa := para W s
  have hA := nq_nn (cs W s)
  have hB := nq_nn (ca W s)
  have hW := nq_nn W
  cases ratOF.total (sub ratR (nq (cs W s)) (nq s)) with
  | inl t =>
    refine Or.inr ?_
    unfold le
    rw [show sub ratR η (ratR.mul (nq (ca W s)) (nq s)) = ratR.add (sub ratR η (ratR.mul (nq (cs W s)) (nq (ca W s))))
      (ratR.mul (nq (ca W s)) (sub ratR (nq (cs W s)) (nq s))) by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ h (ratPos.nn_mul _ _ hB t)
  | inr t =>
    refine Or.inl ?_
    unfold le
    have e : sub ratR (nq (ca W s)) (nq s) = ratR.add (ratR.add (nq W) (nq W)) (ratR.neg (sub ratR (nq (cs W s)) (nq s))) := by
      have : nq (ca W s) = sub ratR (ratR.add (ratR.add (nq W) (nq W)) (ratR.add (nq s) (nq s))) (nq (cs W s)) := by
        rw [← pa]; unfold sub; lib_ring
      rw [this]; unfold sub; lib_ring
    have bs : ratPos.nn (sub ratR (nq (ca W s)) (nq s)) := by rw [e]; exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hW hW) t
    rw [show sub ratR η (ratR.mul (nq (cs W s)) (nq s)) = ratR.add (sub ratR η (ratR.mul (nq (cs W s)) (nq (ca W s))))
      (ratR.mul (nq (cs W s)) (sub ratR (nq (ca W s)) (nq s))) by unfold sub; lib_ring]
    exact ratPos.nn_add _ _ h (ratPos.nn_mul _ _ hA bs)

/-- Polynomial identity behind `same_side`. -/
theorem key_id (W P s : CQ) (η : Q) :
    ratR.neg η =
      ratR.add (sub ratR (ratR.mul (castN ratR 4) (ratR.mul (nq s) (nq s))) (ratR.mul (castN ratR 9) η))
      (ratR.add (ratR.mul (castN ratR 4) (sub ratR η (ratR.mul (nq (ca W s)) (nq s))))
      (ratR.add (ratR.mul (castN ratR 4) (sub ratR η (ratR.mul (nq (cs P s)) (nq s))))
      (ratR.add (ratR.mul (ratR.add (nq s) (nq s)) (sub ratR (nq (ca W P)) (nq (cs W P))))
        (ratR.mul (nq s) (nq (ca (cs (ca W s) (cs P s)) (cs W P))))))) := by
  unfold nq ca cs sub; dsimp only; show _ = _; lib_ring

theorem same_side (W P s : CQ) (η : Q) (he : PosE ratR ratPos η)
    (hp : le ratR ratPos (ratR.mul (nq (cs P s)) (nq s)) η)
    (hW : le ratR ratPos (nq (cs (cm W W) (cm s s))) η)
    (hr : le ratR ratPos (nq (cs W P)) (nq (ca W P)))
    (hL : le ratR ratPos (ratR.mul (castN ratR 9) η) (ratR.mul (castN ratR 4) (ratR.mul (nq s) (nq s)))) :
    le ratR ratPos (ratR.mul (nq (cs W s)) (nq s)) η := by
  cases near_one W s η hW with
  | inl t => exact t
  | inr t =>
    exfalso
    unfold le at hp hr hL t
    have hn : ratPos.nn (ratR.neg η) := by
      rw [key_id W P s η]
      have hs := nq_nn s
      exact ratPos.nn_add _ _ hL (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 4) t)
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (LibOF.nn_castN ratR ratPos 4) hp)
          (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hs hs) hr) (ratPos.nn_mul _ _ hs (nq_nn _)))))
    exact he.2 (ratOF.antisymm η he.1 hn)

end LibCxBranch2

#print axioms LibCxBranch2.near_one
#print axioms LibCxBranch2.key_id
#print axioms LibCxBranch2.same_side
