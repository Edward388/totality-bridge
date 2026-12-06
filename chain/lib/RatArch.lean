/-
  lib/RatArch.lean — T46 shared library: ℚ is Archimedean, so the Archimedean theorems of the library (LibGeomCauchy.geom_cauchy,
  riemann_cauchy, …) apply over ℚ and to Cauchy reals over ℚ.
    castN_rat     castN n = n/1 in LibRat.ratR
    rat_arch      ∀ x : ℚ, ∃ n, x ≤ castN n   (n = |numerator of x|)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GeomCauchy
import lib.RatField

namespace LibRatArch
open DetChain LibRing LibCS LibGron LibRat

theorem one_pos : 0 < 1 := Nat.succ_le_succ (Nat.zero_le 0)

theorem castN_rat : ∀ n : Nat, castN ratR n = normQ (Int.ofNat n) 1 one_pos
  | 0 => rfl
  | n + 1 => by
    show addQ oneQ (castN ratR n) = normQ (Int.ofNat (n + 1)) 1 one_pos
    rw [castN_rat n]
    show addQ (normQ 1 1 one_pos) (normQ (Int.ofNat n) 1 one_pos) = _
    rw [add_nn]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    show (1 * Int.ofNat 1 + Int.ofNat n * Int.ofNat 1) * Int.ofNat 1 = (Int.ofNat n + 1) * Int.ofNat 1
    lib_int

theorem gap (num : Int) (den : Nat) (hd : 0 < den) :
    ∃ k : Nat, Int.ofNat (absN num) * Int.ofNat den + -num * Int.ofNat 1 = Int.ofNat k := by
  cases den with
  | zero => exact absurd hd (Nat.lt_irrefl 0)
  | succ d =>
    cases num with
    | ofNat a =>
      refine ⟨a * d, ?_⟩
      show Int.ofNat a * (Int.ofNat d + 1) + -Int.ofNat a * 1 = Int.ofNat a * Int.ofNat d
      lib_int
    | negSucc a =>
      exact ⟨(a + 1) * (d + 1) + (a + 1) * 1, rfl⟩

/-- **ℚ is Archimedean.** -/
theorem rat_arch (x : Q) : ∃ n, le ratR ratPos x (castN ratR n) := by
  refine ⟨absN x.num, ?_⟩
  show NN (addQ (castN ratR (absN x.num)) (negQ x))
  obtain ⟨k, hk⟩ := gap x.num x.den x.den_pos
  generalize absN x.num = n at hk ⊢
  rw [castN_rat, self_norm x, neg_n, add_nn]
  exact nn_normQ _ ⟨k, hk⟩

end LibRatArch

#print axioms LibRatArch.castN_rat
#print axioms LibRatArch.gap
#print axioms LibRatArch.rat_arch
