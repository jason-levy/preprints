import Brion2D.Brion

/-! # A sanity check: the rational triangle from Example 7.4 of Berline–Vergne -/

namespace Brion2D

/-- The triangle with vertices `(1/3, 1/5)`, `(16/3, 1/7)`, `(37/5, 92/7)`. -/
def bvTriangle : Polygon ℚ 3 where
  v := fun i : ZMod 3 =>
    if i = 0 then (1/3, 1/5) else if i = 1 then (16/3, 1/7) else (37/5, 92/7)
  three_le := le_rfl
  convex := by
    unfold det
    decide +kernel

example : genFun.val (ind bvTriangle.carrier) = ∑ i, genFun.val (ind (bvTriangle.cone i)) :=
  bvTriangle.brion

end Brion2D
