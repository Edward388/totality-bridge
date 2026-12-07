/-
  lib/NatModBridge.lean — T46 shared library, cycle 305 (G1): core Nat.mod to LibMod.md without axioms.

  Core's Nat.mod equations (Nat.mod_eq_of_lt, Nat.div_add_mod, Nat.add_mul_mod_self …) depend on propext, but
  the definitional equations Nat.mod.eq_def, Nat.modCore.eq_def, Nat.modCore.go.eq_def are axiom-free (go is structural recursion on fuel).
    go_eq_md     Nat.modCore.go y hy fuel x _ = md y x
    modCore_md   0 < y ⇒ Nat.modCore x y = md y x
    mod_eq_md    0 < m ⇒ n % m = md m n            (so LibMod's theorems apply to %)
    div_eq_dv    0 < m ⇒ n / m = dv m n            (Nat.div.eq_def, Nat.div.go.eq_def are also axiom-free)
    half_mul_odd t odd, 0 < k ⇒ (t·k) % (2k) = k     (the key line of agent2's half_split_general)
  Nat.gcd already uses Quot.sound (well-founded recursion) from its definitional equation Nat.gcd.eq_def, so there is no general bridge — use decide on a range, or redefine via LibGcd/fgcd.
  (Bridge for agent2 open/OPEN_LEMMAS_HODGE.half_split_general: "core Nat.mod … depend on propext".)
  Lean 4 core only, no axioms.
-/
import lib.ModN
import lib.NatSub

namespace LibNatMod
open LibMod

theorem md_sub {y x : Nat} (hy : 0 < y) (h : y ≤ x) : md y x = md y (x - y) := by
  have e : x = (x - y) + y * 1 := by rw [show y * 1 = y by lib_nat, LibNatSub.sub_add h]
  conv => lhs; rw [e]
  exact md_add_mul hy (x - y) 1

theorem go_eq_md (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (hf : x < fuel), Nat.modCore.go y hy fuel x hf = md y x
  | 0, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, x, hf => by
    rw [Nat.modCore.go.eq_def]
    dsimp only
    cases hd : Nat.decLe y x with
    | isTrue h =>
      exact (go_eq_md y hy fuel (x - y) _).trans (md_sub hy h).symm
    | isFalse h =>
      exact (md_of_lt hy (Nat.lt_of_not_le h)).symm

theorem modCore_md {x y : Nat} (hy : 0 < y) : Nat.modCore x y = md y x := by
  rw [Nat.modCore.eq_def]
  cases hd : Nat.decLt 0 y with
  | isTrue h =>
    exact go_eq_md y h (x + 1) x (Nat.lt_succ_self x)
  | isFalse h => exact absurd hy h

/-- **n % m = md m n** (0 < m), without axioms. -/
theorem mod_eq_md {m : Nat} (hm : 0 < m) : ∀ n, n % m = md m n
  | 0 => (Nat.zero_mod m).trans rfl
  | n + 1 => by
    show Nat.mod (n + 1) m = md m (n + 1)
    rw [Nat.mod.eq_def]
    show (if m ≤ n + 1 then Nat.modCore (n + 1) m else n + 1) = md m (n + 1)
    cases hd : Nat.decLe m (n + 1) with
    | isTrue h => exact modCore_md hm
    | isFalse h => exact (md_of_lt hm (Nat.lt_of_not_le h)).symm

theorem dv_sub {y x : Nat} (hy : 0 < y) (h : y ≤ x) : dv y x = dv y (x - y) + 1 := by
  have e1 := spec y (x - y)
  have hx : x = y * (dv y (x - y) + 1) + md y (x - y) := by
    rw [show y * (dv y (x - y) + 1) + md y (x - y) = (y * dv y (x - y) + md y (x - y)) + y by lib_nat, ← e1,
      LibNatSub.sub_add h]
  exact (md_unique (md_lt hy _) hx).2

theorem dv_small {y x : Nat} (h : x < y) : dv y x = 0 :=
  (md_unique h (show x = y * 0 + x by lib_nat)).2

theorem divgo_eq_dv (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (hf : x < fuel), Nat.div.go y hy fuel x hf = dv y x
  | 0, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, x, hf => by
    rw [Nat.div.go.eq_def]
    dsimp only
    cases hd : Nat.decLe y x with
    | isTrue h =>
      exact (congrArg (· + 1) (divgo_eq_dv y hy fuel (x - y) _)).trans (dv_sub hy h).symm
    | isFalse h => exact (dv_small (Nat.lt_of_not_le h)).symm

/-- **n / m = dv m n** (0 < m), without axioms. -/
theorem div_eq_dv {m : Nat} (hm : 0 < m) (n : Nat) : n / m = dv m n := by
  show Nat.div n m = dv m n
  rw [Nat.div.eq_def]
  cases hd : Nat.decLt 0 m with
  | isTrue h => exact divgo_eq_dv m h (n + 1) n (Nat.lt_succ_self n)
  | isFalse h => exact absurd hm h

/-- **n = m · (n / m) + n % m** (0 < m), without axioms (core Nat.div_add_mod uses propext). -/
theorem div_add_mod' {m : Nat} (hm : 0 < m) (n : Nat) : m * (n / m) + n % m = n := by
  rw [div_eq_dv hm, mod_eq_md hm]; exact (spec m n).symm

theorem half_mul_odd {k : Nat} (hk : 0 < k) (s : Nat) : ((2 * s + 1) * k) % (2 * k) = k := by
  have h2k : 0 < 2 * k := Nat.lt_of_lt_of_le hk (by rw [show 2 * k = k + k by lib_nat]; exact Nat.le_add_left k k)
  rw [mod_eq_md h2k]
  exact (md_unique (show k < 2 * k by rw [show 2 * k = k + k by lib_nat]; exact Nat.lt_add_of_pos_left hk)
    (show (2 * s + 1) * k = 2 * k * s + k by lib_nat)).1

end LibNatMod

#print axioms LibNatMod.go_eq_md
#print axioms LibNatMod.modCore_md
#print axioms LibNatMod.mod_eq_md
#print axioms LibNatMod.div_eq_dv
#print axioms LibNatMod.div_add_mod'
#print axioms LibNatMod.half_mul_odd
