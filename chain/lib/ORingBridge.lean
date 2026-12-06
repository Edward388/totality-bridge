/-
  lib/ORingBridge.lean — T46 shared library, cycle 161: YMChain.ORing (agent3's order) ↔ LibCS.Pos (lib's positive cone).

    posOf O            positive cone from an ORing (nn x := O.le 0 x)
    toO, ofO           LibGron.le K (posOf O) a b ↔ O.le a b   (both directions)
    lib_o_le_lc K O [h…] [c…]    O.le goal from a linear combination of O.le hypotheses with natural coefficients
  So lib's order theorems (Grönwall, Cauchy–Schwarz, Taylor models …) and inequality tactics can be used in agent3's ORing context.
  Lean 4 core only, no axioms.
-/
import lib.OrdLeLC
import YMChain

namespace LibORB
open DetChain LibRing LibCS LibGron Lean Meta Elab Tactic

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem zero_le_sub {a b : R} (h : O.le a b) : O.le K.zero (K.add b (K.neg a)) := by
  have := O.add_le_add a b (K.neg a) (K.neg a) h (O.le_refl _)
  rw [show K.add a (K.neg a) = K.zero by lib_ring] at this; exact this

theorem le_of_zero_le_sub {a b : R} (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have := O.add_le_add K.zero (K.add b (K.neg a)) a a h (O.le_refl _)
  rw [show K.add K.zero a = a by lib_ring, show K.add (K.add b (K.neg a)) a = b by lib_ring] at this; exact this

def posOf : Pos K where
  nn x := O.le K.zero x
  nn_sq x := by
    cases O.le_total K.zero x with
    | inl h => exact O.mul_nonneg x x h h
    | inr h =>
      have hn : O.le K.zero (K.neg x) := by
        have := zero_le_sub K O h
        rw [show K.add K.zero (K.neg x) = K.neg x by lib_ring] at this; exact this
      have := O.mul_nonneg _ _ hn hn
      rw [show K.mul (K.neg x) (K.neg x) = K.mul x x by lib_ring] at this; exact this
  nn_add a b ha hb := by
    have := O.add_le_add _ _ _ _ ha hb
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  nn_mul a b ha hb := O.mul_nonneg a b ha hb
  nn_zero := O.le_refl _

theorem toO {a b : R} (h : le K (posOf K O) a b) : O.le a b := le_of_zero_le_sub K O h
theorem ofO {a b : R} (h : O.le a b) : le K (posOf K O) a b := zero_le_sub K O h

elab "lib_o_le_lc" K:term:max O:term:max " [" hs:term,* "]" " [" cs:term,* "]" : tactic => withMainContext do
  let hs := hs.getElems
  let cs := cs.getElems
  if hs.size != cs.size then throwError "lib_o_le_lc: number of hypotheses and coefficients differ"
  let P ← `(LibORB.posOf $K $O)
  let mut acc ← `(LibOrdLeLC.start $K $P)
  for i in [0:hs.size] do
    acc ← `(LibOrdLeLC.step $K $P $(cs[i]!) $acc (LibORB.ofO $K $O $(hs[i]!)))
  evalTactic (← `(tactic| exact LibORB.toO $K $O (LibOrdLeLC.fin $K $P $acc (by show _ = _; unfold LibRing.castN; lib_ring))))

theorem t1 (x y z : R) (h1 : O.le x y) (h2 : O.le y z) : O.le x z := by lib_o_le_lc K O [h1, h2] [1, 1]
theorem t2 (x y w : R) (h : O.le x y) : O.le (K.add (K.add x x) w) (K.add (K.add y y) w) := by lib_o_le_lc K O [h] [2]

end LibORB

#print axioms LibORB.posOf
#print axioms LibORB.toO
#print axioms LibORB.t1
#print axioms LibORB.t2
