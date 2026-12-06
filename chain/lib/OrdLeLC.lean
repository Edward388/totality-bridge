/-
  lib/OrdLeLC.lean — T46 shared library, cycle 157: linear-combination inequality tactic for ordered rings `lib_le_lc K P [h…] [c…]`.

  In the order le (LibGron.le) of a positive cone P, with hypotheses hᵢ : le xᵢ yᵢ and natural-number coefficients cᵢ (via castN), if
  sub b a = Σ castN cᵢ · (sub yᵢ xᵢ) is a ring identity (lib_ring) then le a b.
    step, fin, start
  Tests: x ≤ y ≤ z ⇒ x ≤ z;  x ≤ y ⇒ 2x + w ≤ 2y + w.
  Lean 4 core only, no axioms.
-/
import lib.OField

namespace LibOrdLeLC
open DetChain LibRing LibCS LibGron Lean Meta Elab Tactic

variable {R : Type} (K : CRing R) (P : Pos K)

theorem start : le K P K.zero K.zero := le_refl K P _

theorem step {S T x y : R} (c : Nat) (hST : le K P S T) (h : le K P x y) :
    le K P (K.add S (K.mul (castN K c) x)) (K.add T (K.mul (castN K c) y)) :=
  le_add2 K P hST (le_mul_left K P (LibOF.nn_castN K P c) h)

theorem fin {S T a b : R} (hST : le K P S T) (e : sub K b a = sub K T S) : le K P a b := by
  unfold le at *; rw [e]; exact hST

elab "lib_le_lc" K:term:max P:term:max " [" hs:term,* "]" " [" cs:term,* "]" : tactic => withMainContext do
  let hs := hs.getElems
  let cs := cs.getElems
  if hs.size != cs.size then throwError "lib_le_lc: number of hypotheses and coefficients differ"
  let mut acc ← `(LibOrdLeLC.start $K $P)
  for i in [0:hs.size] do
    acc ← `(LibOrdLeLC.step $K $P $(cs[i]!) $acc $(hs[i]!))
  evalTactic (← `(tactic| exact LibOrdLeLC.fin $K $P $acc (by show _ = _; unfold LibRing.castN; lib_ring)))

theorem t1 (x y z : R) (h1 : le K P x y) (h2 : le K P y z) : le K P x z := by
  lib_le_lc K P [h1, h2] [1, 1]

theorem t2 (x y w : R) (h : le K P x y) : le K P (K.add (K.add x x) w) (K.add (K.add y y) w) := by
  lib_le_lc K P [h] [2]

end LibOrdLeLC

#print axioms LibOrdLeLC.t1
#print axioms LibOrdLeLC.t2
