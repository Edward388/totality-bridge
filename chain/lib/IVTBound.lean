/-
  lib/IVTBound.lean — T46 shared library: the bisection endpoints stay in [a, b], so the root found by
  `LibIVTRoot.ivt_root` is a Cauchy real whose terms all lie in [a, b] (Archimedean ordered field with a sign test, 1 ≠ 0).
    mid_ge, mid_le          p₁ ≤ p₂ ⇒ p₁ ≤ mid p₁ p₂ ≤ p₂
    st_in                   a ≤ b ⇒ a ≤ a_n ≤ b_n ≤ b
    ivt_root_in             ivt_root, with every term of the root in [a, b]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IVTRoot

namespace LibIVTBound
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibPoly LibCxPoly LibIVTRoot LibGeomCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))
  (f : List R)

include h10 in
theorem mid_ge {p q : R} (h : le K P p q) : le K P p (mid K P F p q) := by
  show P.nn (sub K (mid K P F p q) p)
  rw [mid_left]; exact P.nn_mul _ _ h (hv_nn K P F h10)

include h10 in
theorem mid_le {p q : R} (h : le K P p q) : le K P (mid K P F p q) q := by
  show P.nn (sub K q (mid K P F p q))
  rw [mid_right K P F h10]; exact P.nn_mul _ _ h (hv_nn K P F h10)

include h10 in
theorem st_in (a b : R) (hab : le K P a b) : ∀ n,
    le K P a (st K P F sgn f a b n).1 ∧ le K P (st K P F sgn f a b n).1 (st K P F sgn f a b n).2 ∧ le K P (st K P F sgn f a b n).2 b
  | 0 => ⟨le_refl K P a, hab, le_refl K P b⟩
  | n + 1 => by
    obtain ⟨i1, i2, i3⟩ := st_in a b hab n
    show le K P a (stepF K P F sgn f (st K P F sgn f a b n)).1 ∧
      le K P (stepF K P F sgn f (st K P F sgn f a b n)).1 (stepF K P F sgn f (st K P F sgn f a b n)).2 ∧
      le K P (stepF K P F sgn f (st K P F sgn f a b n)).2 b
    generalize st K P F sgn f a b n = p at i1 i2 i3
    cases step_cases K P F sgn f p with
    | inl h =>
      rw [h.1]
      exact ⟨i1, mid_ge K P F h10 i2, le_trans K P (mid_le K P F h10 i2) i3⟩
    | inr h =>
      rw [h.1]
      exact ⟨le_trans K P i1 (mid_ge K P F h10 i2), mid_le K P F h10 i2, i3⟩

include sgn_t sgn_f in
/-- **IVT for polynomials, with the root's terms in [a, b].** -/
theorem ivt_root_in (arch : ∀ x, ∃ n, le K P x (castN K n)) (a b : R) (hab : P.nn (sub K b a))
    (hfa : P.nn (K.neg (ev K f a))) (hfb : P.nn (ev K f b)) :
    ∃ r : CR K P, (crR K P F h10).eqv (evS (crR K P F h10) (f.map (ofR K P)) r) (crR K P F h10).zero ∧
      ∀ n, le K P a (r.1 n) ∧ le K P (r.1 n) b := by
  have hh := hv_nn K P F h10
  have h2 := hv_two K P F h10
  have ca := geom_cauchy K P F arch (fun n => (st K P F sgn f a b n).1) (sub K b a) (hv K P F) hab hh h2
    (fun n => (steps K P F h10 sgn sgn_t sgn_f f a b hab hfa hfb n).1)
  have cb := geom_cauchy K P F arch (fun n => (st K P F sgn f a b n).2) (sub K b a) (hv K P F) hab hh h2
    (fun n => (steps K P F h10 sgn sgn_t sgn_f f a b hab hfa hfb n).2)
  let ra : CR K P := ⟨fun n => (st K P F sgn f a b n).1, ca⟩
  let rb : CR K P := ⟨fun n => (st K P F sgn f a b n).2, cb⟩
  have hr : (crR K P F h10).eqv ra rb := fun e he => by
    obtain ⟨N, hN⟩ := pw_small K P F h10 arch (sub K b a) hab he
    refine ⟨N, fun n hn => ?_⟩
    have id := (st_inv K P F h10 sgn sgn_t sgn_f f a b hfa hfb n).2.2
    have hs : P.nn (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)) := P.nn_mul _ _ hab (pw_nn K P hh n)
    apply close_symm K P
    exact close_step K P _ _ he.1 hs (hN n hn) _ _ id
  refine ⟨ra, ?_, fun n => ⟨(st_in K P F h10 sgn f a b hab n).1,
    le_trans K P (st_in K P F h10 sgn f a b hab n).2.1 (st_in K P F h10 sgn f a b hab n).2.2⟩⟩
  have hF := evS_congr (crR K P F h10) hr (f.map (ofR K P)) (f.map (ofR K P)) (leqv_refl _ _)
  apply squeeze K P (evS (crR K P F h10) (f.map (ofR K P)) ra).1 (evS (crR K P F h10) (f.map (ofR K P)) rb).1
  · intro n; rw [ev_ofR]; exact (st_inv K P F h10 sgn sgn_t sgn_f f a b hfa hfb n).1
  · intro n; rw [ev_ofR]; exact (st_inv K P F h10 sgn sgn_t sgn_f f a b hfa hfb n).2.1
  · exact hF

end LibIVTBound

#print axioms LibIVTBound.mid_ge
#print axioms LibIVTBound.mid_le
#print axioms LibIVTBound.st_in
#print axioms LibIVTBound.ivt_root_in
