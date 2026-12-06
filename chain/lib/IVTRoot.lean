/-
  lib/IVTRoot.lean — T46 shared library: real roots of polynomials by bisection (intermediate value theorem for polynomials
  over an Archimedean ordered field with a sign test; instance ℚ: real roots of rational polynomials as Cauchy reals,
  e.g. the real embeddings of number fields).
    mid a b, stepF, st          bisection: m = a + (b − a)/2, keep the half where f changes sign
    st_inv                      f(a_n) ≤ 0 ≤ f(b_n), b_n − a_n = (b − a)/2^n
    step_a, step_b              |a_(n+1) − a_n|, |b_(n+1) − b_n| ≤ (b − a)/2^n
    pw_small                    (b − a)/2^n ≤ ε for all large n (Archimedean)
    squeeze                     x_n ≤ 0 ≤ y_n, x ≈ y ⇒ x ≈ 0
    ivt_root                    a ≤ b, f(a) ≤ 0 ≤ f(b) ⇒ ∃ r, f(r) ≈ 0   (r a Cauchy real)
    sgnQ, rat_ivt_root          the instance over ℚ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CxPoly
import lib.RatArch

namespace LibIVTRoot
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibPoly LibCxPoly LibGeomCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)
  (sgn : R → Bool) (sgn_t : ∀ x, sgn x = true → P.nn x) (sgn_f : ∀ x, sgn x = false → P.nn (K.neg x))
  (f : List R)

def hv : R := F.inv (two K)

include F h10 in
theorem two_ne0 : two K ≠ K.zero := two_ne K P F (e := K.one) ⟨LibOF.nn_one K P, h10⟩

include h10 in
theorem hv_two : K.mul (hv K P F) (two K) = K.one := by
  unfold hv; rw [K.mul_comm]; exact F.mul_inv _ (two_ne0 K P F h10)

include h10 in
theorem hv_nn : P.nn (hv K P F) := LibOF.nn_inv K P F _ (nn_two K P) (two_ne0 K P F h10)

include h10 in
theorem hv_hv : K.add (hv K P F) (hv K P F) = K.one := by
  have e := hv_two K P F h10
  unfold two at e
  lib_lc K [e] [K.one]

def mid (a b : R) : R := K.add a (K.mul (sub K b a) (hv K P F))

def stepF (p : R × R) : R × R :=
  cond (sgn (ev K f (mid K P F p.1 p.2))) (p.1, mid K P F p.1 p.2) (mid K P F p.1 p.2, p.2)

def st (a b : R) : Nat → R × R
  | 0 => (a, b)
  | n + 1 => stepF K P F sgn f (st a b n)

theorem step_cases (p : R × R) :
    (stepF K P F sgn f p = (p.1, mid K P F p.1 p.2) ∧ sgn (ev K f (mid K P F p.1 p.2)) = true) ∨
    (stepF K P F sgn f p = (mid K P F p.1 p.2, p.2) ∧ sgn (ev K f (mid K P F p.1 p.2)) = false) := by
  cases hs : sgn (ev K f (mid K P F p.1 p.2)) with
  | true => left; refine ⟨?_, rfl⟩; unfold stepF; rw [hs]; rfl
  | false => right; refine ⟨?_, rfl⟩; unfold stepF; rw [hs]; rfl

theorem mid_left (a b : R) : sub K (mid K P F a b) a = K.mul (sub K b a) (hv K P F) := by
  unfold mid sub; lib_ring

include h10 in
theorem mid_right (a b : R) : sub K b (mid K P F a b) = K.mul (sub K b a) (hv K P F) := by
  have e := hv_hv K P F h10
  unfold mid
  lib_lc K [e] [K.neg (sub K b a)]

include h10 sgn_t sgn_f in
theorem st_inv (a b : R) (hfa : P.nn (K.neg (ev K f a))) (hfb : P.nn (ev K f b)) : ∀ n,
    P.nn (K.neg (ev K f (st K P F sgn f a b n).1)) ∧ P.nn (ev K f (st K P F sgn f a b n).2) ∧
      sub K (st K P F sgn f a b n).2 (st K P F sgn f a b n).1 = K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)
  | 0 => ⟨hfa, hfb, by show sub K b a = K.mul (sub K b a) K.one; lib_ring⟩
  | n + 1 => by
    obtain ⟨ia, ib, id⟩ := st_inv a b hfa hfb n
    show P.nn (K.neg (ev K f (stepF K P F sgn f (st K P F sgn f a b n)).1)) ∧ P.nn (ev K f (stepF K P F sgn f (st K P F sgn f a b n)).2) ∧
      sub K (stepF K P F sgn f (st K P F sgn f a b n)).2 (stepF K P F sgn f (st K P F sgn f a b n)).1
        = K.mul (sub K b a) (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F))
    generalize st K P F sgn f a b n = p at ia ib id
    cases step_cases K P F sgn f p with
    | inl h =>
      rw [h.1]
      refine ⟨ia, sgn_t _ h.2, ?_⟩
      show sub K (mid K P F p.1 p.2) p.1 = _
      rw [mid_left, id]; lib_ring
    | inr h =>
      rw [h.1]
      refine ⟨sgn_f _ h.2, ib, ?_⟩
      show sub K p.2 (mid K P F p.1 p.2) = _
      rw [mid_right K P F h10, id]; lib_ring

theorem close_step (e t : R) (he : P.nn e) (ht : P.nn t) (h' : P.nn (sub K e t)) (x y : R) (hxy : sub K x y = t) :
    Close K P e x y := by
  constructor
  · show P.nn (sub K e (sub K x y)); rw [hxy]; exact h'
  · show P.nn (sub K e (sub K y x))
    have q : sub K e (sub K y x) = K.add e (sub K x y) := by unfold sub; lib_ring
    rw [q, hxy]; exact P.nn_add _ _ he ht

include h10 in
theorem shrink (D : R) (hD : P.nn D) (n : Nat) :
    P.nn (sub K (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) (K.mul D (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F)))) := by
  have e := hv_hv K P F h10
  have q : sub K (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) (K.mul D (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F)))
      = K.mul (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) (hv K P F) := by
    unfold sub; lib_lc K [e] [K.neg (K.mul D (LibGeomCauchy.pw K (hv K P F) n))]
  rw [q]; exact P.nn_mul _ _ (P.nn_mul _ _ hD (pw_nn K P (hv_nn K P F h10) n)) (hv_nn K P F h10)

include h10 sgn_t sgn_f in
theorem steps (a b : R) (hab : P.nn (sub K b a)) (hfa : P.nn (K.neg (ev K f a))) (hfb : P.nn (ev K f b)) (n : Nat) :
    Close K P (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)) (st K P F sgn f a b (n + 1)).1 (st K P F sgn f a b n).1 ∧
    Close K P (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)) (st K P F sgn f a b (n + 1)).2 (st K P F sgn f a b n).2 := by
  have hh := hv_nn K P F h10
  have he : P.nn (K.mul (sub K b a) (LibGeomCauchy.pw K (hv K P F) n)) := P.nn_mul _ _ hab (pw_nn K P hh n)
  have ht : P.nn (K.mul (sub K b a) (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F))) :=
    P.nn_mul _ _ hab (P.nn_mul _ _ (pw_nn K P hh n) hh)
  have hs := shrink K P F h10 (sub K b a) hab n
  have id := (st_inv K P F h10 sgn sgn_t sgn_f f a b hfa hfb n).2.2
  show Close K P _ (stepF K P F sgn f (st K P F sgn f a b n)).1 _ ∧ Close K P _ (stepF K P F sgn f (st K P F sgn f a b n)).2 _
  generalize st K P F sgn f a b n = p at id
  cases step_cases K P F sgn f p with
  | inl h =>
    rw [h.1]
    refine ⟨close_refl K P he _, ?_⟩
    apply close_symm K P
    refine close_step K P _ _ he ht hs _ _ ?_
    show sub K p.2 (mid K P F p.1 p.2) = _
    rw [mid_right K P F h10, id]; lib_ring
  | inr h =>
    rw [h.1]
    refine ⟨?_, close_refl K P he _⟩
    refine close_step K P _ _ he ht hs _ _ ?_
    show sub K (mid K P F p.1 p.2) p.1 = _
    rw [mid_left, id]; lib_ring

include h10 in
theorem pw_mono (D : R) (hD : P.nn D) (N : Nat) : ∀ k,
    le K P (K.mul D (LibGeomCauchy.pw K (hv K P F) (N + k))) (K.mul D (LibGeomCauchy.pw K (hv K P F) N))
  | 0 => le_refl K P _
  | k + 1 => le_trans K P (shrink K P F h10 D hD (N + k)) (pw_mono D hD N k)

include h10 in
theorem pw_small (arch : ∀ x, ∃ n, le K P x (castN K n)) (D : R) (hD : P.nn D) {e : R} (he : PosE K P e) :
    ∃ N, ∀ n, N ≤ n → le K P (K.mul D (LibGeomCauchy.pw K (hv K P F) n)) e := by
  obtain ⟨N, hN⟩ := arch (K.mul D (F.inv e))
  have hX := le_trans K P hN (cast_le_pw2 K P N)
  have c0 : P.nn (K.mul (LibGeomCauchy.pw K (hv K P F) N) e) := P.nn_mul _ _ (pw_nn K P (hv_nn K P F h10) N) he.1
  have m := le_mul_left K P c0 hX
  have hi := F.mul_inv e he.2
  have p2 := pw_two K (hv_two K P F h10) N
  have e1 : K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) N) e) (K.mul D (F.inv e)) = K.mul D (LibGeomCauchy.pw K (hv K P F) N) := by
    lib_lc K [hi] [K.mul D (LibGeomCauchy.pw K (hv K P F) N)]
  have e2 : K.mul (K.mul (LibGeomCauchy.pw K (hv K P F) N) e) (LibGeomCauchy.pw K (two K) N) = e := by
    lib_lc K [p2] [e]
  rw [e1, e2] at m
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := Nat.le.dest hn
  rw [← hk]
  exact le_trans K P (pw_mono K P F h10 D hD N k) m

theorem squeeze (x y : Nat → R) (hx : ∀ n, P.nn (K.neg (x n))) (hy : ∀ n, P.nn (y n)) (hxy : Eqv K P x y) :
    Eqv K P x (constS K.zero) := fun e he => by
  obtain ⟨N, hN⟩ := hxy e he
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · show P.nn (sub K e (sub K (x n) K.zero))
    have q : sub K e (sub K (x n) K.zero) = K.add e (K.neg (x n)) := by unfold sub; lib_ring
    rw [q]; exact P.nn_add _ _ he.1 (hx n)
  · show P.nn (sub K e (sub K K.zero (x n)))
    have c := (hN n hn).2
    have q : sub K e (sub K K.zero (x n)) = K.add (sub K e (sub K (y n) (x n))) (y n) := by unfold sub; lib_ring
    rw [q]; exact P.nn_add _ _ c (hy n)

include sgn_t sgn_f in
/-- **Intermediate value theorem for polynomials**: a sign change gives a real root. -/
theorem ivt_root (arch : ∀ x, ∃ n, le K P x (castN K n)) (a b : R) (hab : P.nn (sub K b a))
    (hfa : P.nn (K.neg (ev K f a))) (hfb : P.nn (ev K f b)) :
    ∃ r : CR K P, (crR K P F h10).eqv (evS (crR K P F h10) (f.map (ofR K P)) r) (crR K P F h10).zero := by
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
  refine ⟨ra, ?_⟩
  have hF := evS_congr (crR K P F h10) hr (f.map (ofR K P)) (f.map (ofR K P)) (leqv_refl _ _)
  apply squeeze K P (evS (crR K P F h10) (f.map (ofR K P)) ra).1 (evS (crR K P F h10) (f.map (ofR K P)) rb).1
  · intro n; rw [ev_ofR]; exact (st_inv K P F h10 sgn sgn_t sgn_f f a b hfa hfb n).1
  · intro n; rw [ev_ofR]; exact (st_inv K P F h10 sgn sgn_t sgn_f f a b hfa hfb n).2.1
  · exact hF

end LibIVTRoot

namespace LibIVTRoot
open DetChain LibRing LibCS LibGron LibCReal LibCxPoly LibRat

/-- sign test on ℚ: the numerator is ≥ 0. -/
def sgnQ (x : Q) : Bool :=
  match x.num with
  | .ofNat _ => true
  | .negSucc _ => false

theorem sgnQ_t (x : Q) (h : sgnQ x = true) : ratPos.nn x := by
  unfold sgnQ at h
  cases e : x.num with
  | ofNat n => exact ⟨n, e⟩
  | negSucc n => rw [e] at h; exact nomatch h

theorem sgnQ_f (x : Q) (h : sgnQ x = false) : ratPos.nn (ratR.neg x) := by
  unfold sgnQ at h
  cases e : x.num with
  | ofNat n => rw [e] at h; exact nomatch h
  | negSucc n =>
    show NN (negQ x)
    rw [self_norm x, neg_n]
    exact nn_normQ _ ⟨n + 1, by rw [e]; rfl⟩

/-- **Rational polynomials with a sign change on [a, b] have a real root.** -/
theorem rat_ivt_root (f : List Q) (a b : Q) (hab : ratPos.nn (sub ratR b a))
    (hfa : ratPos.nn (ratR.neg (LibPoly.ev ratR f a))) (hfb : ratPos.nn (LibPoly.ev ratR f b)) :
    ∃ r : CR ratR ratPos, realQ.eqv (evS realQ (f.map (ofR ratR ratPos)) r) realQ.zero :=
  ivt_root ratR ratPos ratOF LibRat.one_ne_zero sgnQ sgnQ_t sgnQ_f f LibRatArch.rat_arch a b hab hfa hfb

end LibIVTRoot

#print axioms LibIVTRoot.two_ne0
#print axioms LibIVTRoot.hv_two
#print axioms LibIVTRoot.hv_hv
#print axioms LibIVTRoot.step_cases
#print axioms LibIVTRoot.mid_left
#print axioms LibIVTRoot.mid_right
#print axioms LibIVTRoot.st_inv
#print axioms LibIVTRoot.close_step
#print axioms LibIVTRoot.shrink
#print axioms LibIVTRoot.steps
#print axioms LibIVTRoot.pw_mono
#print axioms LibIVTRoot.pw_small
#print axioms LibIVTRoot.squeeze
#print axioms LibIVTRoot.ivt_root
#print axioms LibIVTRoot.sgnQ_t
#print axioms LibIVTRoot.sgnQ_f
#print axioms LibIVTRoot.rat_ivt_root
