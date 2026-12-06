/-
  lib/CxSqrtApprox.lean — T46 shared library: approximate square roots of any chain complex number
  (G3080c3): for every e > 0 there is w with Re(w²) ≈ Re z exactly and |Im(w²) − Im z| ≤ e eventually.

    cx_sqrt_approx   ∀ z, ∀ e > 0, ∃ w, Re(w w) ≈ Re z ∧ ∃ N, ∀ n ≥ N, |Im(w w)_n − Im(z)_n| ≤ e

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxSqrtQ

namespace LibCxSqrtApprox
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCxReal LibRat LibCxSqrtQ

/-- **Approximate complex square roots.** -/
theorem cx_sqrt_approx (z : Cx ratR ratPos) (e : Q) (he : PosE ratR ratPos e) :
    ∃ w : Cx ratR ratPos, realQ.eqv (complexQ.mul w w).1 z.1 ∧
      ∃ N, ∀ n, N ≤ n → Close ratR ratPos e ((complexQ.mul w w).2.1 n) (z.2.1 n) := by
  have hh := half_pos ratR ratPos ratOF he
  obtain ⟨N1, hN1⟩ := z.2.2 _ hh
  obtain ⟨w, hw1, hw2⟩ := cx_sqrt_q z.1 (z.2.1 N1)
  refine ⟨w, hw1, ?_⟩
  obtain ⟨N2, hN2⟩ := hw2 _ hh
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have c1 := hN2 n (le_r hn)
  have c2 := hN1 N1 n (Nat.le_refl N1) (le_l hn)
  have := close_tri ratR ratPos c1 c2
  rw [half_add ratR ratPos ratOF he] at this
  exact this

end LibCxSqrtApprox

#print axioms LibCxSqrtApprox.cx_sqrt_approx
