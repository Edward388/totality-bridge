/-
  lib/RingZ.lean — T46 shared library, cycle 806 (basis for G755): `lib_ringz` — a commutative-ring normalizer that stays fast with large integer coefficients.

  lib_ring represents a polynomial as a list of signed monomials with repetition, so a coefficient n becomes n terms (constP = rep … n):
  identities such as 1728 = c₄³ − c₆² time out in the kernel. Here
    coefficient (p, n) : Nat × Nat  (value p − n; no Int, uses the kernel's Nat acceleration)
    term (coefficient, sorted variable list); a polynomial is a list sorted and merged by monomial order (LibRing.leL)
    ins (on insertion, adds coefficients of equal monomials, normalized as (p − n, n − p)), addPZ, mulPZ, negPZ, powPZ, clean (drops zero coefficients)
    nfz, eval_nfz, soundZ;  tactic `lib_ringz` (goals of the same form as lib_ring)
  Lean 4 core only, no axioms (the tactic's proof term is rechecked by the kernel).
-/
import lib.RingTac

namespace LibRingZ
open DetChain LibRing

abbrev C := Nat × Nat
abbrev TZ := C × List Nat
abbrev PZ := List TZ

def cadd (a b : C) : C := (a.1 + b.1, a.2 + b.2)
def cmul (a b : C) : C := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def ccan (a : C) : C := (a.1 - a.2, a.2 - a.1)

def ins (t : TZ) : PZ → PZ
  | [] => [t]
  | u :: p => cond (eqL t.2 u.2) ((ccan (cadd t.1 u.1), u.2) :: p) (cond (leL t.2 u.2) (t :: u :: p) (u :: ins t p))

def addPZ (p q : PZ) : PZ := p.foldr ins q
def mulTZ (t : TZ) (q : PZ) : PZ := q.map (fun u => (cmul t.1 u.1, sortN (t.2 ++ u.2)))
def mulPZ : PZ → PZ → PZ
  | [], _ => []
  | t :: p, q => addPZ (mulTZ t q) (mulPZ p q)
def negPZ (p : PZ) : PZ := p.map (fun t => ((t.1.2, t.1.1), t.2))
def constZ : Int → PZ
  | .ofNat n => [((n, 0), [])]
  | .negSucc n => [((0, n + 1), [])]
def powPZ (p : PZ) : Nat → PZ
  | 0 => [((1, 0), [])]
  | n + 1 => mulPZ (powPZ p n) p
def clean : PZ → PZ
  | [] => []
  | t :: p => cond (Nat.beq t.1.1 0 && Nat.beq t.1.2 0) (clean p) (t :: clean p)

def nfz0 : E → PZ
  | .var i => [((1, 0), [i])]
  | .zero => []
  | .one => [((1, 0), [])]
  | .const c => constZ c
  | .add a b => addPZ (nfz0 a) (nfz0 b)
  | .mul a b => mulPZ (nfz0 a) (nfz0 b)
  | .neg a => negPZ (nfz0 a)
  | .sub a b => addPZ (nfz0 a) (negPZ (nfz0 b))
  | .pow a n => powPZ (nfz0 a) n

def nfz (e : E) : PZ := clean (nfz0 e)

section Sound
variable {R : Type} (K : CRing R)

def evalC (c : C) : R := K.add (castN K c.1) (K.neg (castN K c.2))
def evalTZ (ρ : Nat → R) (t : TZ) : R := K.mul (evalC K t.1) (evalM K ρ t.2)
def evalPZ (ρ : Nat → R) : PZ → R
  | [] => K.zero
  | t :: p => K.add (evalTZ K ρ t) (evalPZ ρ p)

theorem castN_add' (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by show castN K a = K.add (castN K a) K.zero; generalize castN K a = x; lib_ring
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [castN_add' a b]; generalize castN K a = x; generalize castN K b = y; lib_ring

theorem castN_mul' (a : Nat) : ∀ b, castN K (a * b) = K.mul (castN K a) (castN K b)
  | 0 => by show K.zero = K.mul (castN K a) K.zero; generalize castN K a = x; lib_ring
  | b + 1 => by
    show castN K (a * b + a) = K.mul (castN K a) (K.add K.one (castN K b))
    rw [castN_add', castN_mul' a b]; generalize castN K a = x; generalize castN K b = y; lib_ring

theorem evalC_cadd (a b : C) : evalC K (cadd a b) = K.add (evalC K a) (evalC K b) := by
  show K.add (castN K (a.1 + b.1)) (K.neg (castN K (a.2 + b.2))) = _
  rw [castN_add', castN_add']; unfold evalC
  generalize castN K a.1 = p; generalize castN K a.2 = q; generalize castN K b.1 = r; generalize castN K b.2 = s; lib_ring

theorem evalC_cmul (a b : C) : evalC K (cmul a b) = K.mul (evalC K a) (evalC K b) := by
  show K.add (castN K (a.1 * b.1 + a.2 * b.2)) (K.neg (castN K (a.1 * b.2 + a.2 * b.1))) = _
  rw [castN_add', castN_add', castN_mul', castN_mul', castN_mul', castN_mul']; unfold evalC
  generalize castN K a.1 = p; generalize castN K a.2 = q; generalize castN K b.1 = r; generalize castN K b.2 = s; lib_ring

theorem can_aux : ∀ p n : Nat, K.add (castN K (p - n)) (K.neg (castN K (n - p))) = K.add (castN K p) (K.neg (castN K n))
  | 0, n => by rw [Nat.zero_sub, Nat.sub_zero]
  | p + 1, 0 => by rw [Nat.zero_sub, Nat.sub_zero]
  | p + 1, n + 1 => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ, can_aux p n]
    show _ = K.add (K.add K.one (castN K p)) (K.neg (K.add K.one (castN K n)))
    generalize castN K p = x; generalize castN K n = y; lib_ring

theorem evalC_ccan (a : C) : evalC K (ccan a) = evalC K a := can_aux K a.1 a.2

variable (ρ : Nat → R)

theorem evalPZ_ins (t : TZ) : ∀ p, evalPZ K ρ (ins t p) = K.add (evalTZ K ρ t) (evalPZ K ρ p)
  | [] => rfl
  | u :: p => by
    show evalPZ K ρ (cond (eqL t.2 u.2) _ _) = _
    cases he : eqL t.2 u.2 with
    | true =>
      have e := eqL_eq _ _ he
      show K.add (K.mul (evalC K (ccan (cadd t.1 u.1))) (evalM K ρ u.2)) (evalPZ K ρ p)
        = K.add (K.mul (evalC K t.1) (evalM K ρ t.2)) (K.add (K.mul (evalC K u.1) (evalM K ρ u.2)) (evalPZ K ρ p))
      rw [evalC_ccan, evalC_cadd, e]
      generalize evalC K t.1 = a; generalize evalC K u.1 = b; generalize evalM K ρ u.2 = m; generalize evalPZ K ρ p = q; lib_ring
    | false =>
      show evalPZ K ρ (cond (leL t.2 u.2) _ _) = _
      cases leL t.2 u.2 with
      | true => rfl
      | false =>
        show K.add (evalTZ K ρ u) (evalPZ K ρ (ins t p)) = K.add (evalTZ K ρ t) (K.add (evalTZ K ρ u) (evalPZ K ρ p))
        rw [evalPZ_ins t p]
        generalize evalTZ K ρ t = a; generalize evalTZ K ρ u = b; generalize evalPZ K ρ p = q; lib_ring

theorem evalPZ_add : ∀ p q, evalPZ K ρ (addPZ p q) = K.add (evalPZ K ρ p) (evalPZ K ρ q)
  | [], q => by show evalPZ K ρ q = K.add K.zero _; generalize evalPZ K ρ q = x; lib_ring
  | t :: p, q => by
    show evalPZ K ρ (ins t (addPZ p q)) = _
    rw [evalPZ_ins, evalPZ_add p q]
    show _ = K.add (K.add (evalTZ K ρ t) (evalPZ K ρ p)) _
    generalize evalTZ K ρ t = a; generalize evalPZ K ρ p = b; generalize evalPZ K ρ q = c; lib_ring

theorem evalPZ_mulTZ (t : TZ) : ∀ q, evalPZ K ρ (mulTZ t q) = K.mul (evalTZ K ρ t) (evalPZ K ρ q)
  | [] => by show K.zero = K.mul _ K.zero; generalize evalTZ K ρ t = a; lib_ring
  | u :: q => by
    show K.add (K.mul (evalC K (cmul t.1 u.1)) (evalM K ρ (sortN (t.2 ++ u.2)))) (evalPZ K ρ (mulTZ t q)) = _
    rw [evalC_cmul, evalM_sortN, evalM_append, evalPZ_mulTZ t q]
    show _ = K.mul (K.mul (evalC K t.1) (evalM K ρ t.2)) (K.add (K.mul (evalC K u.1) (evalM K ρ u.2)) (evalPZ K ρ q))
    unfold evalTZ
    generalize evalC K t.1 = a; generalize evalM K ρ t.2 = b; generalize evalC K u.1 = c; generalize evalM K ρ u.2 = d
    generalize evalPZ K ρ q = e; lib_ring

theorem evalPZ_mul : ∀ p q, evalPZ K ρ (mulPZ p q) = K.mul (evalPZ K ρ p) (evalPZ K ρ q)
  | [], q => by show K.zero = K.mul K.zero _; generalize evalPZ K ρ q = x; lib_ring
  | t :: p, q => by
    show evalPZ K ρ (addPZ (mulTZ t q) (mulPZ p q)) = _
    rw [evalPZ_add, evalPZ_mulTZ, evalPZ_mul p q]
    show _ = K.mul (K.add (evalTZ K ρ t) (evalPZ K ρ p)) _
    generalize evalTZ K ρ t = a; generalize evalPZ K ρ p = b; generalize evalPZ K ρ q = c; lib_ring

theorem evalPZ_neg : ∀ p, evalPZ K ρ (negPZ p) = K.neg (evalPZ K ρ p)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | t :: p => by
    show K.add (K.mul (K.add (castN K t.1.2) (K.neg (castN K t.1.1))) (evalM K ρ t.2)) (evalPZ K ρ (negPZ p))
      = K.neg (K.add (K.mul (K.add (castN K t.1.1) (K.neg (castN K t.1.2))) (evalM K ρ t.2)) (evalPZ K ρ p))
    rw [evalPZ_neg p]
    generalize castN K t.1.1 = a; generalize castN K t.1.2 = b; generalize evalM K ρ t.2 = m; generalize evalPZ K ρ p = q; lib_ring

theorem evalPZ_const (c : Int) : evalPZ K ρ (constZ c) = castZ K c := by
  cases c with
  | ofNat n => show K.add (K.mul (K.add (castN K n) (K.neg K.zero)) K.one) K.zero = castN K n; generalize castN K n = x; lib_ring
  | negSucc n =>
    show K.add (K.mul (K.add K.zero (K.neg (castN K (n + 1)))) K.one) K.zero = K.neg (castN K (n + 1))
    generalize castN K (n + 1) = x; lib_ring

theorem evalPZ_pow (p : PZ) : ∀ n, evalPZ K ρ (powPZ p n) = pw K (evalPZ K ρ p) n
  | 0 => by show K.add (K.mul (K.add (K.add K.one K.zero) (K.neg K.zero)) K.one) K.zero = K.one; lib_ring
  | n + 1 => by
    show evalPZ K ρ (mulPZ (powPZ p n) p) = K.mul (pw K (evalPZ K ρ p) n) (evalPZ K ρ p)
    rw [evalPZ_mul, evalPZ_pow p n]

theorem evalPZ_clean : ∀ p, evalPZ K ρ (clean p) = evalPZ K ρ p
  | [] => rfl
  | t :: p => by
    show evalPZ K ρ (cond (Nat.beq t.1.1 0 && Nat.beq t.1.2 0) _ _) = _
    cases h : (Nat.beq t.1.1 0 && Nat.beq t.1.2 0) with
    | true =>
      have h1 := Nat.eq_of_beq_eq_true (LibRing.and_true_l h)
      have h2 := Nat.eq_of_beq_eq_true (LibRing.and_true_r h)
      show evalPZ K ρ (clean p) = K.add (K.mul (K.add (castN K t.1.1) (K.neg (castN K t.1.2))) (evalM K ρ t.2)) (evalPZ K ρ p)
      rw [evalPZ_clean p, h1, h2]
      show _ = K.add (K.mul (K.add K.zero (K.neg K.zero)) _) _
      generalize evalM K ρ t.2 = m; generalize evalPZ K ρ p = q; lib_ring
    | false =>
      show K.add (evalTZ K ρ t) (evalPZ K ρ (clean p)) = _
      rw [evalPZ_clean p]; rfl

theorem eval_nfz0 : ∀ e, eval K ρ e = evalPZ K ρ (nfz0 e)
  | .var i => by show ρ i = K.add (K.mul (K.add (K.add K.one K.zero) (K.neg K.zero)) (K.mul (ρ i) K.one)) K.zero; generalize ρ i = x; lib_ring
  | .zero => rfl
  | .one => by show K.one = K.add (K.mul (K.add (K.add K.one K.zero) (K.neg K.zero)) K.one) K.zero; lib_ring
  | .const c => (evalPZ_const K ρ c).symm
  | .add a b => by show K.add _ _ = _; rw [eval_nfz0 a, eval_nfz0 b]; exact (evalPZ_add K ρ _ _).symm
  | .mul a b => by show K.mul _ _ = _; rw [eval_nfz0 a, eval_nfz0 b]; exact (evalPZ_mul K ρ _ _).symm
  | .neg a => by show K.neg _ = _; rw [eval_nfz0 a]; exact (evalPZ_neg K ρ _).symm
  | .sub a b => by
    show K.add _ (K.neg _) = _; rw [eval_nfz0 a, eval_nfz0 b]
    show _ = evalPZ K ρ (addPZ (nfz0 a) (negPZ (nfz0 b)))
    rw [evalPZ_add, evalPZ_neg]
  | .pow a n => by show pw K _ n = _; rw [eval_nfz0 a]; exact (evalPZ_pow K ρ _ n).symm

theorem eval_nfz (e : E) : eval K ρ e = evalPZ K ρ (nfz e) := by
  rw [eval_nfz0]; exact (evalPZ_clean K ρ _).symm

theorem soundZ (a b : E) (h : nfz a = nfz b) : eval K ρ a = eval K ρ b := by
  rw [eval_nfz K ρ a, eval_nfz K ρ b, h]

end Sound
end LibRingZ

namespace LibRingZ.Tac
open Lean Meta Elab Tactic

/-- `lib_ringz`: closes commutative-ring equalities, fast even with large coefficients (same form as lib_ring). -/
elab "lib_ringz" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (_, lhs, rhs) := t.eq? | throwError "lib_ringz: goal is not an equality"
  let some (R, K) := (LibRing.Tac.findK lhs).orElse (fun _ => LibRing.Tac.findK rhs)
    | throwError "lib_ringz: could not find CRing operations"
  let ((a, ea), as1) ← (LibRing.Tac.reify lhs).run #[]
  let ((b, eb), as2) ← (LibRing.Tac.reify rhs).run as1
  unless decide (LibRingZ.nfz a = LibRingZ.nfz b) do
    throwError "lib_ringz: normal forms differ"
  let lst ← mkListLit R as2.toList
  let ρ := mkApp3 (mkConst ``LibRing.asg) R K lst
  let nfa := mkApp (mkConst ``LibRingZ.nfz) ea
  let nfb := mkApp (mkConst ``LibRingZ.nfz) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``LibRingZ.soundZ) #[R, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end LibRingZ.Tac

section Tests
open DetChain LibRing
variable {R : Type} (K : CRing R)
theorem LibRingZ.test_big (x : R) : K.mul (K.mul (K.mul (castN K 24) x) (K.mul (castN K 24) x)) (K.mul (castN K 24) x)
    = K.mul (castN K 13824) (K.mul (K.mul x x) x) := by lib_ringz
end Tests

#print axioms LibRingZ.soundZ
#print axioms LibRingZ.test_big
