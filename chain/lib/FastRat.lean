/-
  lib/FastRat.lean — T46 shared library, cycle 101: fast computation in ℚ (normalization via core operations + verification).

    dvF g a            a / g (core), verified by q·g = a, otherwise LibMod.dv
    dvF_eq             g > 0 ⇒ dvF g a = dv g a   (if the check passes the quotient is correct, otherwise dv itself)
    divIF, divIF_eq    integer version
    numF n d, denF n d numerator/denominator of normQ n d, fast (fgcd, dvF)
    numF_eq, denF_eq   = (normQ n d hd).num, .den
    add_num/add_den/mul_num/mul_den    numerator/denominator of sums/products in ratR = numF/denF (so compute by rw then decide)
  (agent3 CERT plan "core Rat does not reduce by decide": lib's ℚ computes fast in the kernel via these equations.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FastGcd
import lib.Rat

namespace LibFastRat
open LibMod LibRat LibInt

def dvF (g a : Nat) : Nat := cond (Nat.beq a ((a / g) * g)) (a / g) (dv g a)

theorem dvF_eq {g : Nat} (a : Nat) (hg : 0 < g) : dvF g a = dv g a := by
  unfold dvF
  cases hb : Nat.beq a ((a / g) * g) with
  | false => rfl
  | true =>
    have e := LibMod.beq_true hb
    exact ((md_unique hg (q := a / g) (r := 0) (by rw [show g * (a / g) + 0 = a / g * g by lib_nat]; exact e)).2).symm

def divIF (n : Int) (g : Nat) : Int :=
  match n with
  | .ofNat a => Int.ofNat (dvF g a)
  | .negSucc a => - Int.ofNat (dvF g (a + 1))

theorem divIF_eq (n : Int) {g : Nat} (hg : 0 < g) : divIF n g = divI n g := by
  cases n with
  | ofNat a => show Int.ofNat (dvF g a) = Int.ofNat (dv g a); rw [dvF_eq _ hg]
  | negSucc a => show -Int.ofNat (dvF g (a + 1)) = -Int.ofNat (dv g (a + 1)); rw [dvF_eq _ hg]

def numF (n : Int) (d : Nat) : Int := divIF n (LibFastGcd.fgcd (absN n) d)
def denF (n : Int) (d : Nat) : Nat := dvF (LibFastGcd.fgcd (absN n) d) d

theorem numF_eq (n : Int) (d : Nat) (hd : 0 < d) : numF n d = (normQ n d hd).num := by
  unfold numF
  rw [LibFastGcd.fgcd_eq _ _ hd]
  exact divIF_eq n (LibGcdF.gcd_pos hd)

theorem denF_eq (n : Int) (d : Nat) (hd : 0 < d) : denF n d = (normQ n d hd).den := by
  unfold denF
  rw [LibFastGcd.fgcd_eq _ _ hd]
  exact dvF_eq d (LibGcdF.gcd_pos hd)

theorem add_num (x y : Q) : (addQ x y).num = numF (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) (x.den * y.den) :=
  (numF_eq _ _ _).symm
theorem add_den (x y : Q) : (addQ x y).den = denF (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) (x.den * y.den) :=
  (denF_eq _ _ _).symm
theorem mul_num (x y : Q) : (mulQ x y).num = numF (x.num * y.num) (x.den * y.den) := (numF_eq _ _ _).symm
theorem mul_den (x y : Q) : (mulQ x y).den = denF (x.num * y.num) (x.den * y.den) := (denF_eq _ _ _).symm

/-- Test: normalizing a large fraction is fast in the kernel. 123456789012/987654321098 = 61728394506/493827160549. -/
example : numF 123456789012 987654321098 = 61728394506 := by decide
example : denF 123456789012 987654321098 = 493827160549 := by decide

end LibFastRat

#print axioms LibFastRat.dvF_eq
#print axioms LibFastRat.numF_eq
#print axioms LibFastRat.denF_eq
#print axioms LibFastRat.add_num
