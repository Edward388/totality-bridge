/-
  lib/CxBranch.lean — T46 shared library: rational complex numbers as pairs, and the choice of a square-root branch
  closest to a previous value (G3080c4(ii)).
    cm, ca, cs, cn, nq       product, sum, difference, negation, squared norm |z|² on ℚ × ℚ
    nq_nn, nq_mul            |z|² ≥ 0, |zw|² = |z|²|w|²
    para                     |z + w|² + |z − w|² = 2|z|² + 2|w|²
    diff_sq                  (W − s)(W + s) = W² − s²
    sel, sel_sq, sel_rule    sel w p ∈ {w, −w} with the same square, and |sel − p|² ≤ |sel + p|²
    branch, branch_sq, branch_rule   W_0 = f 0, W_{n+1} = sel (f (n+1)) W_n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxRatSqrt2

namespace LibCxBranch
open DetChain LibRing LibCS LibGron LibCauchy LibRat LibIVTRoot

abbrev CQ : Type := Q × Q

def cm (z w : CQ) : CQ := (sub ratR (ratR.mul z.1 w.1) (ratR.mul z.2 w.2), ratR.add (ratR.mul z.1 w.2) (ratR.mul z.2 w.1))
def ca (z w : CQ) : CQ := (ratR.add z.1 w.1, ratR.add z.2 w.2)
def cs (z w : CQ) : CQ := (sub ratR z.1 w.1, sub ratR z.2 w.2)
def cn (z : CQ) : CQ := (ratR.neg z.1, ratR.neg z.2)
def nq (z : CQ) : Q := ratR.add (ratR.mul z.1 z.1) (ratR.mul z.2 z.2)

theorem nq_nn (z : CQ) : ratPos.nn (nq z) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

theorem nq_mul (z w : CQ) : nq (cm z w) = ratR.mul (nq z) (nq w) := by unfold nq cm sub; dsimp only; lib_ring

theorem para (z w : CQ) : ratR.add (nq (ca z w)) (nq (cs z w)) = ratR.add (ratR.add (nq z) (nq z)) (ratR.add (nq w) (nq w)) := by
  unfold nq ca cs sub; dsimp only; lib_ring

theorem diff_sq (W s : CQ) : cm (cs W s) (ca W s) = cs (cm W W) (cm s s) := by
  unfold cm cs ca sub; refine Prod.ext ?_ ?_ <;> dsimp only <;> lib_ring

theorem cn_sq (w : CQ) : cm (cn w) (cn w) = cm w w := by
  unfold cm cn sub; refine Prod.ext ?_ ?_ <;> dsimp only <;> lib_ring

theorem nq_cn_add (w p : CQ) : nq (ca (cn w) p) = nq (cs w p) := by unfold nq ca cn cs sub; dsimp only; lib_ring
theorem nq_cn_sub (w p : CQ) : nq (cs (cn w) p) = nq (ca w p) := by unfold nq ca cn cs sub; dsimp only; lib_ring

/-- Keep w if |w + p|² ≥ |w − p|², otherwise take −w. -/
def sel (w p : CQ) : CQ := cond (sgnQ (sub ratR (nq (ca w p)) (nq (cs w p)))) w (cn w)

theorem sel_pm (w p : CQ) : sel w p = w ∨ sel w p = cn w := by
  unfold sel; cases sgnQ (sub ratR (nq (ca w p)) (nq (cs w p))) with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem sel_sq (w p : CQ) : cm (sel w p) (sel w p) = cm w w := by
  cases sel_pm w p with
  | inl h => rw [h]
  | inr h => rw [h, cn_sq]

theorem sel_rule (w p : CQ) : le ratR ratPos (nq (cs (sel w p) p)) (nq (ca (sel w p) p)) := by
  unfold sel
  cases hs : sgnQ (sub ratR (nq (ca w p)) (nq (cs w p))) with
  | true => exact sgnQ_t _ hs
  | false =>
    show le ratR ratPos (nq (cs (cn w) p)) (nq (ca (cn w) p))
    unfold le; rw [nq_cn_add, nq_cn_sub]
    have t := sgnQ_f _ hs
    rw [show ratR.neg (sub ratR (nq (ca w p)) (nq (cs w p))) = sub ratR (nq (cs w p)) (nq (ca w p)) by unfold sub; lib_ring] at t
    exact t

/-- The branch-tracking sequence. -/
def branch (f : Nat → CQ) : Nat → CQ
  | 0 => f 0
  | n + 1 => sel (f (n + 1)) (branch f n)

theorem branch_sq (f : Nat → CQ) : ∀ n, cm (branch f n) (branch f n) = cm (f n) (f n)
  | 0 => rfl
  | _ + 1 => sel_sq _ _

theorem branch_rule (f : Nat → CQ) (n : Nat) :
    le ratR ratPos (nq (cs (branch f (n + 1)) (branch f n))) (nq (ca (branch f (n + 1)) (branch f n))) :=
  sel_rule _ _

end LibCxBranch

#print axioms LibCxBranch.nq_nn
#print axioms LibCxBranch.nq_mul
#print axioms LibCxBranch.para
#print axioms LibCxBranch.diff_sq
#print axioms LibCxBranch.cn_sq
#print axioms LibCxBranch.nq_cn_add
#print axioms LibCxBranch.nq_cn_sub
#print axioms LibCxBranch.sel_pm
#print axioms LibCxBranch.sel_sq
#print axioms LibCxBranch.sel_rule
#print axioms LibCxBranch.branch_sq
#print axioms LibCxBranch.branch_rule
