/-
  lib/SqMono.lean — T46 shared library, cycle 179: monotonicity of squaring — 0 ≤ x ≤ q ⇒ x² ≤ q² (ordered ring; no inverses needed).

    sq_le_sq       positive-cone version
    sq_le_sq_O     ORing version
  (converse of SqLe.)
  Lean 4 core only, no axioms.
-/
import lib.ORingBridge

namespace LibSqMono
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (P : Pos K)

theorem sq_le_sq {x q : R} (hx : P.nn x) (h : le K P x q) : le K P (K.mul x x) (K.mul q q) := by
  unfold le at h ⊢
  -- q² − x² = (q − x)(q − x) + 2 x (q − x)
  rw [show sub K (K.mul q q) (K.mul x x)
    = K.add (K.mul (sub K q x) (sub K q x)) (K.add (K.mul x (sub K q x)) (K.mul x (sub K q x))) by lib_ring]
  exact P.nn_add _ _ (P.nn_sq _) (P.nn_add _ _ (P.nn_mul _ _ hx h) (P.nn_mul _ _ hx h))

variable (O : YMChain.ORing K)

theorem sq_le_sq_O {x q : R} (hx : O.le K.zero x) (h : O.le x q) : O.le (K.mul x x) (K.mul q q) :=
  LibORB.toO K O (sq_le_sq K (LibORB.posOf K O) hx (LibORB.ofO K O h))

end LibSqMono

#print axioms LibSqMono.sq_le_sq
#print axioms LibSqMono.sq_le_sq_O
