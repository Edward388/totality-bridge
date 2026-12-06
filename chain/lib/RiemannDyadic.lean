/-
  lib/RiemannDyadic.lean — T46 shared library: Riemann sums under dyadic refinement (lib version of totality2
  ns/RiemannRefine + ns/RiemannStep, without the NS chain), over a commutative ring with a positive cone.
    sumN f n       Σ_{k<n} f k (recursive)
    sumN_pair      Σ_{i<2n} g_i = Σ_{k<n} (g_{2k} + g_{2k+1})
    refine_diff    Σ_{i<2n} h'·g_i − Σ_{k<n} (h' + h')·f_k = Σ_{k<n} h'·((g_{2k} − f_k) + (g_{2k+1} − f_k))
    close_cmul     Close e x y, c ≥ 0 ⇒ Close (c·e) (c·x) (c·y)
    close_sumN     termwise Close ⇒ Close of the sums
    riemann_step   h' ≥ 0, |g_{2k} − f_k| ≤ ε, |g_{2k+1} − f_k| ≤ δ (k < n) ⇒
                   |Σ_{i<2n} h'·g_i − Σ_{k<n} 2h'·f_k| ≤ Σ_{k<n} h'·(ε + δ)
  (agent1: constant terms of automorphic forms as Riemann integrals over ℝ^d/ℤ^d on dyadic grids.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchyMul

namespace LibRiemannDyadic
open DetChain LibRing LibCS LibGron LibCauchy

section Gen
variable {R : Type} (K : CRing R)

def sumN (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sumN f n) (f n)

theorem sumN_congr (f g : Nat → R) (h : ∀ k, f k = g k) : ∀ n, sumN K f n = sumN K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (sumN K f n) (f n) = K.add (sumN K g n) (g n)
    rw [sumN_congr f g h n, h n]

theorem sumN_pair (g : Nat → R) : ∀ n, sumN K g (2 * n) = sumN K (fun k => K.add (g (2 * k)) (g (2 * k + 1))) n
  | 0 => rfl
  | n + 1 => by
    show K.add (K.add (sumN K g (2 * n)) (g (2 * n))) (g (2 * n + 1))
      = K.add (sumN K (fun k => K.add (g (2 * k)) (g (2 * k + 1))) n) (K.add (g (2 * n)) (g (2 * n + 1)))
    rw [sumN_pair g n]; lib_ring

theorem sumN_lin (f g : Nat → R) : ∀ n,
    K.add (sumN K f n) (K.neg (sumN K g n)) = sumN K (fun k => K.add (f k) (K.neg (g k))) n
  | 0 => by show K.add K.zero (K.neg K.zero) = K.zero; lib_ring
  | n + 1 => by
    show K.add (K.add (sumN K f n) (f n)) (K.neg (K.add (sumN K g n) (g n)))
      = K.add (sumN K (fun k => K.add (f k) (K.neg (g k))) n) (K.add (f n) (K.neg (g n)))
    rw [← sumN_lin f g n]; lib_ring

theorem refine_diff (h' : R) (f g : Nat → R) (n : Nat) :
    K.add (sumN K (fun i => K.mul h' (g i)) (2 * n)) (K.neg (sumN K (fun k => K.mul (K.add h' h') (f k)) n))
      = sumN K (fun k => K.mul h' (K.add (K.add (g (2 * k)) (K.neg (f k))) (K.add (g (2 * k + 1)) (K.neg (f k))))) n := by
  rw [sumN_pair K (fun i => K.mul h' (g i)) n, sumN_lin]
  exact sumN_congr K _ _ (fun k => by lib_ring) n

theorem sumN_zero : ∀ n, K.zero = sumN K (fun _ => K.zero) n
  | 0 => rfl
  | n + 1 => by
    show K.zero = K.add (sumN K (fun _ => K.zero) n) K.zero
    rw [← sumN_zero n]; lib_ring

variable (P : Pos K)

theorem close_cmul {e x y c : R} (hc : P.nn c) (h : Close K P e x y) :
    Close K P (K.mul c e) (K.mul c x) (K.mul c y) := by
  constructor
  · rw [show sub K (K.mul c x) (K.mul c y) = K.mul c (sub K x y) by unfold sub; lib_ring]
    exact le_mul_left K P hc h.1
  · rw [show sub K (K.mul c y) (K.mul c x) = K.mul c (sub K y x) by unfold sub; lib_ring]
    exact le_mul_left K P hc h.2

theorem close_sumN (e x y : Nat → R) : ∀ n, (∀ k, k < n → Close K P (e k) (x k) (y k)) →
    Close K P (sumN K e n) (sumN K x n) (sumN K y n)
  | 0, _ => close_refl K P P.nn_zero K.zero
  | n + 1, h => close_add K P (close_sumN e x y n (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem riemann_step (h' ε δ : R) (hh : P.nn h') (f g : Nat → R) (n : Nat)
    (h1 : ∀ k, k < n → Close K P ε (g (2 * k)) (f k)) (h2 : ∀ k, k < n → Close K P δ (g (2 * k + 1)) (f k)) :
    Close K P (sumN K (fun _ => K.mul h' (K.add ε δ)) n)
      (sumN K (fun i => K.mul h' (g i)) (2 * n)) (sumN K (fun k => K.mul (K.add h' h') (f k)) n) := by
  apply close_of_sub K P
  have e := refine_diff K h' f g n
  rw [show sub K (sumN K (fun i => K.mul h' (g i)) (2 * n)) (sumN K (fun k => K.mul (K.add h' h') (f k)) n)
      = K.add (sumN K (fun i => K.mul h' (g i)) (2 * n)) (K.neg (sumN K (fun k => K.mul (K.add h' h') (f k)) n)) from rfl, e]
  rw [sumN_zero K n]
  refine close_sumN K P _ _ _ n (fun k hk => ?_)
  have a := close_sub K P (h1 k hk)
  have b := close_sub K P (h2 k hk)
  have c := close_cmul K P hh (close_add K P a b)
  rw [show K.mul h' (K.add K.zero K.zero) = K.zero by lib_ring] at c
  exact c

end Gen
end LibRiemannDyadic

#print axioms LibRiemannDyadic.sumN_congr
#print axioms LibRiemannDyadic.sumN_pair
#print axioms LibRiemannDyadic.sumN_lin
#print axioms LibRiemannDyadic.refine_diff
#print axioms LibRiemannDyadic.sumN_zero
#print axioms LibRiemannDyadic.close_cmul
#print axioms LibRiemannDyadic.close_sumN
#print axioms LibRiemannDyadic.riemann_step
