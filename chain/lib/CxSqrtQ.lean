/-
  lib/CxSqrtQ.lean — T46 shared library: square roots of chain complex numbers a + b i with a a Cauchy
  real and b rational (G3080c2; native step toward totality-bridge `Bridge.cx_sqrt_exists`).

    sq_nn                 x · x ≥ 0
    half_nonneg           x ≥ 0 ⇒ x · (1/2) ≥ 0
    cr_sqrt_pt            cr_sqrt with every term of the root ≥ 0
    cx_sqrt_q             ∃ w, w · w ≈ (a, b)   (w = (√((r + a)/2), ±√((r − a)/2)), r = √(a² + b²))

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PosCR
import lib.CxReal

namespace LibCxSqrtQ
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibCxReal LibRat LibSqrtSeq LibIVTRoot LibCRealOrd
  LibCRSqrt LibSqUniq LibSqMonoCR LibPosCR

abbrev RR : Type := CR ratR ratPos

/-- 1/2 in ℚ. -/
abbrev H : Q := hv ratR ratPos ratOF

theorem hh1 : ratR.add H H = ratR.one := hv_hv ratR ratPos ratOF LibRat.one_ne_zero

section Gen
variable {R : Type} (K : CRing R)

theorem k_half (x e h : R) :
    sub K (K.mul x h) (K.neg e) =
      K.add (K.mul (sub K x (K.neg e)) h) (K.add (K.mul e h) (sub K e (K.mul e (K.add h h)))) := by
  unfold sub; lib_ring

theorem k_re (r a h : R) :
    K.add (K.mul (K.add r (K.neg (K.neg a))) h) (K.neg (K.mul (K.add r (K.neg a)) h)) = K.mul a (K.add h h) := by
  lib_ring

theorem k_four (r a h : R) :
    K.add (K.add (K.mul (K.mul (K.add r (K.neg (K.neg a))) h) (K.mul (K.add r (K.neg a)) h))
                 (K.mul (K.mul (K.add r (K.neg (K.neg a))) h) (K.mul (K.add r (K.neg a)) h)))
          (K.add (K.mul (K.mul (K.add r (K.neg (K.neg a))) h) (K.mul (K.add r (K.neg a)) h))
                 (K.mul (K.mul (K.add r (K.neg (K.neg a))) h) (K.mul (K.add r (K.neg a)) h))) =
      K.mul (K.add (K.mul r r) (K.neg (K.mul a a))) (K.mul (K.add h h) (K.add h h)) := by
  lib_ring

theorem k_sq4 (u v : R) :
    K.mul (K.add (K.mul u v) (K.mul v u)) (K.add (K.mul u v) (K.mul v u)) =
      K.add (K.add (K.mul (K.mul u u) (K.mul v v)) (K.mul (K.mul u u) (K.mul v v)))
            (K.add (K.mul (K.mul u u) (K.mul v v)) (K.mul (K.mul u u) (K.mul v v))) := by
  lib_ring

end Gen

theorem sq_nn (x : RR) : NonNeg ratR ratPos (realQ.mul x x) := nn_nonneg fun n => ratPos.nn_sq (x.1 n)

/-- x ≥ 0 ⇒ x · (1/2) ≥ 0. -/
theorem half_nonneg {x : RR} (hx : NonNeg ratR ratPos x) : NonNeg ratR ratPos (realQ.mul x (ofR ratR ratPos H)) := by
  intro e he
  obtain ⟨N, hN⟩ := hx e he
  refine ⟨N, fun n hn => ?_⟩
  have h0 : sub ratR e (ratR.mul e (ratR.add H H)) = ratR.zero := by rw [hh1]; unfold sub; lib_ring
  show ratPos.nn (sub ratR (ratR.mul (x.1 n) H) (ratR.neg e))
  rw [k_half, h0]
  have hH := hv_nn ratR ratPos ratOF LibRat.one_ne_zero
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (hN n hn) hH)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ he.1 hH) ratPos.nn_zero)

/-- cr_sqrt, with every term of the root nonnegative. -/
theorem cr_sqrt_pt (x : RR) (hx : NonNeg ratR ratPos x) :
    ∃ y : RR, (∀ n, ratPos.nn (y.1 n)) ∧ realQ.eqv (realQ.mul y y) x := by
  let y : RR := ⟨sqS x, sq_cauchy x⟩
  refine ⟨y, fun n => ?_, ?_⟩
  · obtain ⟨i1, _⟩ := sq_bracket (posQ (x.1 n)) (posQ_nn _) n
    have := i1; unfold le at this
    rw [show sub ratR (sqLo (posQ (x.1 n)) n) ratR.zero = sqLo (posQ (x.1 n)) n by unfold sub; lib_ring] at this
    exact this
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

/-- **Square roots of a + b i, a a Cauchy real, b rational.** -/
theorem cx_sqrt_q (a : RR) (b : Q) :
    ∃ w : Cx ratR ratPos, complexQ.eqv (complexQ.mul w w) (a, ofR ratR ratPos b) := by
  let B : RR := ofR ratR ratPos b
  have hS : NonNeg ratR ratPos (realQ.add (realQ.mul a a) (realQ.mul B B)) :=
    nonneg_add ratR ratPos ratOF LibRat.one_ne_zero (sq_nn a) (sq_nn B)
  obtain ⟨r, hr0, hr2⟩ := cr_sqrt _ hS
  have hrB : realQ.eqv (realQ.add (realQ.mul r r) (realQ.neg (realQ.mul a a))) (realQ.mul B B) :=
    realQ.trans (realQ.add_congr hr2 (realQ.refl _)) (eqv_of_pt ratR ratPos fun n => by
      show ratR.add (ratR.add (ratR.mul (a.1 n) (a.1 n)) (ratR.mul b b)) (ratR.neg (ratR.mul (a.1 n) (a.1 n))) =
        ratR.mul b b
      lib_ring)
  have hra : NonNeg ratR ratPos (realQ.add r (realQ.neg a)) :=
    abs_ge' a r hr0 (nonneg_congr ratR ratPos ratOF LibRat.one_ne_zero (sq_nn B) (realQ.symm hrB))
  have hna : realQ.eqv (realQ.add (realQ.mul r r) (realQ.neg (realQ.mul (realQ.neg a) (realQ.neg a))))
      (realQ.add (realQ.mul r r) (realQ.neg (realQ.mul a a))) := eqv_of_pt ratR ratPos fun n => by
    show ratR.add (ratR.mul (r.1 n) (r.1 n)) (ratR.neg (ratR.mul (ratR.neg (a.1 n)) (ratR.neg (a.1 n)))) =
      ratR.add (ratR.mul (r.1 n) (r.1 n)) (ratR.neg (ratR.mul (a.1 n) (a.1 n)))
    lib_ring
  have hra' : NonNeg ratR ratPos (realQ.add r (realQ.neg (realQ.neg a))) :=
    abs_ge' (realQ.neg a) r hr0
      (nonneg_congr ratR ratPos ratOF LibRat.one_ne_zero (sq_nn B) (realQ.symm (realQ.trans hna hrB)))
  let P : RR := realQ.mul (realQ.add r (realQ.neg (realQ.neg a))) (ofR ratR ratPos H)
  let M : RR := realQ.mul (realQ.add r (realQ.neg a)) (ofR ratR ratPos H)
  obtain ⟨U, hUp, hU2⟩ := cr_sqrt_pt P (half_nonneg hra')
  obtain ⟨V, hVp, hV2⟩ := cr_sqrt_pt M (half_nonneg hra)
  -- real part: U² − V² ≈ a
  have hRe : realQ.eqv (realQ.add (realQ.mul U U) (realQ.neg (realQ.mul V V))) a :=
    realQ.trans (realQ.add_congr hU2 (realQ.neg_congr hV2)) (eqv_of_pt ratR ratPos fun n => by
      show ratR.add (ratR.mul (ratR.add (r.1 n) (ratR.neg (ratR.neg (a.1 n)))) H)
        (ratR.neg (ratR.mul (ratR.add (r.1 n) (ratR.neg (a.1 n))) H)) = a.1 n
      rw [k_re, hh1]; lib_ring)
  -- imaginary part: T = UV + VU, T ≥ 0, T² ≈ b²
  let T : RR := realQ.add (realQ.mul U V) (realQ.mul V U)
  have hT : NonNeg ratR ratPos T := nn_nonneg fun n =>
    ratPos.nn_add _ _ (ratPos.nn_mul _ _ (hUp n) (hVp n)) (ratPos.nn_mul _ _ (hVp n) (hUp n))
  let Q4 : RR := realQ.mul (realQ.mul U U) (realQ.mul V V)
  have e1 : realQ.eqv (realQ.mul T T) (realQ.add (realQ.add Q4 Q4) (realQ.add Q4 Q4)) :=
    eqv_of_pt ratR ratPos fun n => k_sq4 ratR (U.1 n) (V.1 n)
  have e2 : realQ.eqv Q4 (realQ.mul P M) := realQ.mul_congr hU2 hV2
  have e3 := realQ.add_congr (realQ.add_congr e2 e2) (realQ.add_congr e2 e2)
  have e4 : realQ.eqv (realQ.add (realQ.add (realQ.mul P M) (realQ.mul P M)) (realQ.add (realQ.mul P M) (realQ.mul P M)))
      (realQ.add (realQ.mul r r) (realQ.neg (realQ.mul a a))) := eqv_of_pt ratR ratPos fun n => by
    show ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.add (r.1 n) (ratR.neg (ratR.neg (a.1 n)))) H)
        (ratR.mul (ratR.add (r.1 n) (ratR.neg (a.1 n))) H))
        (ratR.mul (ratR.mul (ratR.add (r.1 n) (ratR.neg (ratR.neg (a.1 n)))) H)
        (ratR.mul (ratR.add (r.1 n) (ratR.neg (a.1 n))) H)))
      (ratR.add (ratR.mul (ratR.mul (ratR.add (r.1 n) (ratR.neg (ratR.neg (a.1 n)))) H)
        (ratR.mul (ratR.add (r.1 n) (ratR.neg (a.1 n))) H))
        (ratR.mul (ratR.mul (ratR.add (r.1 n) (ratR.neg (ratR.neg (a.1 n)))) H)
        (ratR.mul (ratR.add (r.1 n) (ratR.neg (a.1 n))) H))) =
      ratR.add (ratR.mul (r.1 n) (r.1 n)) (ratR.neg (ratR.mul (a.1 n) (a.1 n)))
    rw [k_four, hh1]; lib_ring
  have hTB : realQ.eqv (realQ.mul T T) (realQ.mul B B) :=
    realQ.trans e1 (realQ.trans e3 (realQ.trans e4 hrB))
  -- |b| and the sign
  cases hs : sgnQ b with
  | true =>
    have hB0 : NonNeg ratR ratPos B := nn_nonneg fun _ => sgnQ_t b hs
    have hTb := sq_uniq T B hT hB0 hTB
    exact ⟨(U, V), hRe, hTb⟩
  | false =>
    let C : RR := ofR ratR ratPos (ratR.neg b)
    have hC0 : NonNeg ratR ratPos C := nn_nonneg fun _ => sgnQ_f b hs
    have hCB : realQ.eqv (realQ.mul C C) (realQ.mul B B) := eqv_of_pt ratR ratPos fun _ => by
      show ratR.mul (ratR.neg b) (ratR.neg b) = ratR.mul b b
      lib_ring
    have hTC := sq_uniq T C hT hC0 (realQ.trans hTB (realQ.symm hCB))
    refine ⟨(U, realQ.neg V), ?_, ?_⟩
    · show realQ.eqv (realQ.add (realQ.mul U U) (realQ.neg (realQ.mul (realQ.neg V) (realQ.neg V)))) a
      refine realQ.trans (eqv_of_pt ratR ratPos fun n => ?_) hRe
      show ratR.add (ratR.mul (U.1 n) (U.1 n)) (ratR.neg (ratR.mul (ratR.neg (V.1 n)) (ratR.neg (V.1 n)))) =
        ratR.add (ratR.mul (U.1 n) (U.1 n)) (ratR.neg (ratR.mul (V.1 n) (V.1 n)))
      lib_ring
    · show realQ.eqv (realQ.add (realQ.mul U (realQ.neg V)) (realQ.mul (realQ.neg V) U)) B
      have n1 : realQ.eqv (realQ.add (realQ.mul U (realQ.neg V)) (realQ.mul (realQ.neg V) U)) (realQ.neg T) :=
        eqv_of_pt ratR ratPos fun n => by
          show ratR.add (ratR.mul (U.1 n) (ratR.neg (V.1 n))) (ratR.mul (ratR.neg (V.1 n)) (U.1 n)) =
            ratR.neg (ratR.add (ratR.mul (U.1 n) (V.1 n)) (ratR.mul (V.1 n) (U.1 n)))
          lib_ring
      have n2 : realQ.eqv (realQ.neg C) B := eqv_of_pt ratR ratPos fun _ => by
        show ratR.neg (ratR.neg b) = b
        lib_ring
      exact realQ.trans n1 (realQ.trans (realQ.neg_congr hTC) n2)

end LibCxSqrtQ

#print axioms LibCxSqrtQ.hh1
#print axioms LibCxSqrtQ.k_half
#print axioms LibCxSqrtQ.k_re
#print axioms LibCxSqrtQ.k_four
#print axioms LibCxSqrtQ.k_sq4
#print axioms LibCxSqrtQ.sq_nn
#print axioms LibCxSqrtQ.half_nonneg
#print axioms LibCxSqrtQ.cr_sqrt_pt
#print axioms LibCxSqrtQ.cx_sqrt_q
