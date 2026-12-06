/-
  lib/SqLe.lean — T46 shared library, cycle 178: comparing squares — x² ≤ q², 0 ≤ q ⇒ x ≤ q (ordered field).

    le_of_sq_le       LibOF version (via inverse: (q − x) = (q² − x²)(q + x)⁻¹)
    le_of_sq_le_O     ORing + inverse version (O.le)
  (General version of totality2 ns/DyadicSmallGlobal.le_of_sq_le.)
  Lean 4 core only, no axioms.
-/
import lib.ORingField

namespace LibSqLe
open DetChain LibRing LibCS LibGron

variable {R : Type} [DecidableEq R] (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

include F in
theorem le_of_sq_le {x q : R} (hq : P.nn q) (h : le K P (K.mul x x) (K.mul q q)) : le K P x q := by
  cases F.total x with
  | inr hx =>
    -- x ≤ 0 ≤ q
    unfold le
    rw [show sub K q x = K.add q (K.neg x) by lib_ring]; exact P.nn_add _ _ hq hx
  | inl hx =>
    have hs : P.nn (K.add q x) := P.nn_add _ _ hq hx
    unfold le at h ⊢
    cases decEq (K.add q x) K.zero with
    | isTrue h0 =>
      -- x = −q: q − x = q + q
      rw [show sub K q x = K.add (K.add q q) (K.neg (K.add q x)) by lib_ring, h0,
        show K.add (K.add q q) (K.neg K.zero) = K.add q q by lib_ring]
      exact P.nn_add _ _ hq hq
    | isFalse h0 =>
      have hi := F.mul_inv _ h0
      rw [show sub K q x = K.mul (sub K (K.mul q q) (K.mul x x)) (F.inv (K.add q x)) by
        calc sub K q x = K.mul (sub K q x) (K.mul (K.add q x) (F.inv (K.add q x))) := by rw [hi]; lib_ring
          _ = _ := by lib_ring]
      exact P.nn_mul _ _ h (LibOF.nn_inv K P F _ hs h0)

variable (O : YMChain.ORing K) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hinv in
theorem le_of_sq_le_O {x q : R} (hq : O.le K.zero q) (h : O.le (K.mul x x) (K.mul q q)) : O.le x q :=
  LibORB.toO K O (le_of_sq_le K (LibORB.posOf K O) (LibORF.ofORing K O inv hinv) hq (LibORB.ofO K O h))

end LibSqLe

#print axioms LibSqLe.le_of_sq_le
#print axioms LibSqLe.le_of_sq_le_O
