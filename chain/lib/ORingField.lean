/-
  lib/ORingField.lean — T46 shared library, cycle 163: ORing + inverse ⇒ LibOF.OF (lib's ordered-field theorems in agent3's context).

    ofORing K O inv hinv      : LibOF.OF K (posOf K O)
  agent3's ym/OField.OF O has inv and mul_inv, so directly `ofORing K O F.inv F.mul_inv`.
  Then LibOF (zero inequalities, discriminant, young, bernoulli), LibCauchy, LibGeomB.gsum_le, LibTM … can be used with the order of O (passing via toO/ofO).
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge

namespace LibORF
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

def ofORing (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one) : LibOF.OF K (LibORB.posOf K O) where
  inv := inv
  mul_inv := hinv
  total x := by
    cases O.le_total K.zero x with
    | inl h => exact Or.inl h
    | inr h =>
      right
      have := LibORB.zero_le_sub K O h
      show O.le K.zero (K.neg x)
      rw [show K.add K.zero (K.neg x) = K.neg x by lib_ring] at this; exact this
  antisymm x h1 h2 := by
    have h2' : O.le x K.zero := by
      apply LibORB.le_of_zero_le_sub K O
      show O.le K.zero (K.add K.zero (K.neg x))
      rw [show K.add K.zero (K.neg x) = K.neg x by lib_ring]; exact h2
    exact O.le_antisymm _ _ h2' h1

end LibORF

#print axioms LibORF.ofORing
