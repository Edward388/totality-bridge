/-
  lib/GeomCauchy.lean — T46 shared library: geometric control gives Cauchy sequences in an Archimedean ordered field.
    pw h n                   h^n (recursive)
    pw_two                   h·2 = 1 ⇒ h^n·2^n = 1
    cast_le_pw2              n ≤ 2^n
    tl D h n k, tl_eq        Σ_{i<k} D h^(n+i) + 2 D h^(n+k) = 2 D h^n   (h·2 = 1)
    close_tel                |s_(i+1) − s_i| ≤ D h^i ⇒ |s_(n+k) − s_n| ≤ Σ_{i<k} D h^(n+i)
    geom_cauchy              arch, D, h ≥ 0, h·2 = 1, |s_(i+1) − s_i| ≤ D h^i ⇒ s is Cauchy
    riemann_cauchy           dyadic Riemann sums (LibRiemannDyadic.riemann_step) with budget ≤ D h^j are Cauchy
  (lib version of totality2 ns/RealLinear.cauchy_lin + ns/RiemannCauchy.riemann_cauchy; agent1 request.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RiemannDyadic
import lib.LinComb

namespace LibGeomCauchy
open DetChain LibRing LibCS LibGron LibCauchy LibRiemannDyadic

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

def pw (h : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pw h n) h

theorem pw_nn {h : R} (hh : P.nn h) : ∀ n, P.nn (pw K h n)
  | 0 => LibOF.nn_one K P
  | n + 1 => P.nn_mul _ _ (pw_nn hh n) hh

theorem pw_two {h : R} (hh2 : K.mul h (two K) = K.one) : ∀ n, K.mul (pw K h n) (pw K (two K) n) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | n + 1 => by
    have ih := pw_two hh2 n
    show K.mul (K.mul (pw K h n) h) (K.mul (pw K (two K) n) (two K)) = K.one
    lib_lc K [ih, hh2] [K.mul h (two K), K.one]

theorem nn_two : P.nn (two K) := P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)

theorem one_le_pw2 : ∀ n, le K P K.one (pw K (two K) n)
  | 0 => le_refl K P K.one
  | n + 1 => by
    have ih := one_le_pw2 n
    have hn : P.nn (pw K (two K) n) := pw_nn K P (nn_two K P) n
    show P.nn (sub K (K.mul (pw K (two K) n) (two K)) K.one)
    have e : sub K (K.mul (pw K (two K) n) (two K)) K.one = K.add (sub K (pw K (two K) n) K.one) (pw K (two K) n) := by
      unfold sub two; lib_ring
    rw [e]; exact P.nn_add _ _ ih hn

theorem cast_le_pw2 : ∀ n, le K P (castN K n) (pw K (two K) n)
  | 0 => by
    show P.nn (sub K K.one K.zero)
    have e : sub K K.one K.zero = K.one := by unfold sub; lib_ring
    rw [e]; exact LibOF.nn_one K P
  | n + 1 => by
    have a := le_add2 K P (one_le_pw2 K P n) (cast_le_pw2 n)
    have e : K.add (pw K (two K) n) (pw K (two K) n) = K.mul (pw K (two K) n) (two K) := by unfold two; lib_ring
    rw [e] at a
    exact a

def tl (D h : R) (n : Nat) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (tl D h n k) (K.mul D (pw K h (n + k)))

theorem tl_eq (D h : R) (hh2 : K.mul h (two K) = K.one) (n : Nat) : ∀ k,
    K.add (tl K D h n k) (K.mul (two K) (K.mul D (pw K h (n + k)))) = K.mul (two K) (K.mul D (pw K h n))
  | 0 => by show K.add K.zero (K.mul (two K) (K.mul D (pw K h n))) = _; lib_ring
  | k + 1 => by
    have ih := tl_eq D h hh2 n k
    show K.add (K.add (tl K D h n k) (K.mul D (pw K h (n + k)))) (K.mul (two K) (K.mul D (K.mul (pw K h (n + k)) h)))
      = K.mul (two K) (K.mul D (pw K h n))
    unfold two at ih hh2 ⊢
    lib_lc K [ih, hh2] [K.one, K.mul D (pw K h (n + k))]

theorem tl_le (D h : R) (hD : P.nn D) (hh : P.nn h) (hh2 : K.mul h (two K) = K.one) (n k : Nat) :
    le K P (tl K D h n k) (K.mul (two K) (K.mul D (pw K h n))) := by
  show P.nn (sub K (K.mul (two K) (K.mul D (pw K h n))) (tl K D h n k))
  have e : sub K (K.mul (two K) (K.mul D (pw K h n))) (tl K D h n k) = K.mul (two K) (K.mul D (pw K h (n + k))) := by
    have t := tl_eq K D h hh2 n k
    rw [← t]; unfold sub; lib_ring
  rw [e]; exact P.nn_mul _ _ (nn_two K P) (P.nn_mul _ _ hD (pw_nn K P hh _))

theorem close_tel (s : Nat → R) (D h : R) (hs : ∀ i, Close K P (K.mul D (pw K h i)) (s (i + 1)) (s i))
    (hD : P.nn D) (hh : P.nn h) (n : Nat) : ∀ k, Close K P (tl K D h n k) (s (n + k)) (s n)
  | 0 => close_refl K P P.nn_zero (s n)
  | k + 1 => by
    have c := close_tri K P (hs (n + k)) (close_tel s D h hs hD hh n k)
    show Close K P (K.add (tl K D h n k) (K.mul D (pw K h (n + k)))) (s (n + k + 1)) (s n)
    rw [K.add_comm]; exact c

theorem geom_cauchy (G : LibOF.OF K P) (arch : ∀ x, ∃ n, le K P x (castN K n)) (s : Nat → R) (D h : R) (hD : P.nn D) (hh : P.nn h)
    (hh2 : K.mul h (two K) = K.one) (hs : ∀ i, Close K P (K.mul D (pw K h i)) (s (i + 1)) (s i)) : Cauchy K P s := by
  intro e he
  obtain ⟨N, hN⟩ := arch (K.mul (K.mul (two K) (two K)) (K.mul D (G.inv e)))
  have hX := le_trans K P hN (cast_le_pw2 K P N)
  have c0 : P.nn (K.mul (pw K h N) e) := P.nn_mul _ _ (pw_nn K P hh N) he.1
  have m := le_mul_left K P c0 hX
  have hi := G.mul_inv e he.2
  have p2 := pw_two K hh2 N
  have e1 : K.mul (K.mul (pw K h N) e) (K.mul (K.mul (two K) (two K)) (K.mul D (G.inv e)))
      = K.add (K.mul (two K) (K.mul D (pw K h N))) (K.mul (two K) (K.mul D (pw K h N))) := by
    unfold two
    lib_lc K [hi] [K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul D (pw K h N))]
  have e2 : K.mul (K.mul (pw K h N) e) (pw K (two K) N) = e := by
    lib_lc K [p2] [e]
  rw [e1, e2] at m
  refine ⟨N, fun a b ha hb => ?_⟩
  obtain ⟨i, hi'⟩ := Nat.le.dest ha
  obtain ⟨j, hj'⟩ := Nat.le.dest hb
  have ca := close_tel K P s D h hs hD hh N i
  have cb := close_tel K P s D h hs hD hh N j
  rw [hi'] at ca
  rw [hj'] at cb
  have c := close_tri K P ca (close_symm K P cb)
  exact close_mono K P (le_trans K P (le_add2 K P (tl_le K P D h hD hh hh2 N i) (tl_le K P D h hD hh hh2 N j)) m) c

/-- **Dyadic Riemann sums converge** (agent1: constant terms as Riemann integrals). -/
theorem riemann_cauchy (G : LibOF.OF K P) (arch : ∀ x, ∃ n, le K P x (castN K n)) (S : Nat → R) (n : Nat → Nat)
    (hp ε δ : Nat → R) (f : Nat → Nat → R) (D h : R) (hD : P.nn D) (hh : P.nn h) (hh2 : K.mul h (two K) = K.one)
    (hpn : ∀ j, P.nn (hp j))
    (hS0 : ∀ j, S j = sumN K (fun k => K.mul (K.add (hp j) (hp j)) (f j k)) (n j))
    (hS1 : ∀ j, S (j + 1) = sumN K (fun i => K.mul (hp j) (f (j + 1) i)) (2 * n j))
    (h1 : ∀ j k, k < n j → Close K P (ε j) (f (j + 1) (2 * k)) (f j k))
    (h2 : ∀ j k, k < n j → Close K P (δ j) (f (j + 1) (2 * k + 1)) (f j k))
    (hb : ∀ j, le K P (sumN K (fun _ => K.mul (hp j) (K.add (ε j) (δ j))) (n j)) (K.mul D (pw K h j))) :
    Cauchy K P S := by
  refine geom_cauchy K P G arch S D h hD hh hh2 (fun j => ?_)
  have c := riemann_step K P (hp j) (ε j) (δ j) (hpn j) (f j) (f (j + 1)) (n j) (h1 j) (h2 j)
  rw [← hS0 j, ← hS1 j] at c
  exact close_mono K P (hb j) c

end LibGeomCauchy

#print axioms LibGeomCauchy.pw_nn
#print axioms LibGeomCauchy.pw_two
#print axioms LibGeomCauchy.nn_two
#print axioms LibGeomCauchy.one_le_pw2
#print axioms LibGeomCauchy.cast_le_pw2
#print axioms LibGeomCauchy.tl_eq
#print axioms LibGeomCauchy.tl_le
#print axioms LibGeomCauchy.close_tel
#print axioms LibGeomCauchy.geom_cauchy
#print axioms LibGeomCauchy.riemann_cauchy
