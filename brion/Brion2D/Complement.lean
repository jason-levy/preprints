import Brion2D.Polygon

/-!
# Complement maps in dimension 2

A *complement map* assigns to every rational subspace `L ⊆ ℚ²` a complementary subspace. In
dimension 2 the only nontrivial case is a line `L = ℚ u`, and there are no compatibility
conditions, so a complement map is just a choice, for each rational line, of a transverse line.
We record it by a vector `c u` spanning the complement of `ℚ u`.

The construction of Berline–Vergne, which uses the orthogonal complement for a rational scalar
product `Q`, is the special case `ComplementMap.ofScalarProduct`. The functions `μ` and the
local Euler–Maclaurin formula will be developed for an arbitrary `ComplementMap`.
-/

noncomputable section

namespace Brion2D

/-- A complement map on `ℚ²`: to each nonzero `u` a vector `c u` transverse to `u`, such that the
line spanned by `c u` depends only on the line spanned by `u`. -/
structure ComplementMap where
  /-- A vector spanning the chosen complement of the line `ℚ u`. -/
  c : ℚ × ℚ → ℚ × ℚ
  transverse : ∀ u, u ≠ 0 → det u (c u) ≠ 0
  line_invariant : ∀ u (t : ℚ), u ≠ 0 → t ≠ 0 → ∃ s : ℚ, s ≠ 0 ∧ c (t • u) = s • c u

/-- A rational scalar product on `ℚ²`, given by a positive definite symmetric matrix
`[[q₁₁, q₁₂], [q₁₂, q₂₂]]`. -/
structure ScalarProduct where
  q₁₁ : ℚ
  q₁₂ : ℚ
  q₂₂ : ℚ
  pos_def : ∀ u : ℚ × ℚ, u ≠ 0 → 0 < q₁₁ * u.1 ^ 2 + 2 * q₁₂ * u.1 * u.2 + q₂₂ * u.2 ^ 2

/-- The Berline–Vergne choice: the `Q`-orthogonal complement. For `u ≠ 0`, the vector
`(-(Qu)₂, (Qu)₁)` is `Q`-orthogonal to `u`. -/
def ComplementMap.ofScalarProduct (Q : ScalarProduct) : ComplementMap where
  c u := (-(Q.q₁₂ * u.1 + Q.q₂₂ * u.2), Q.q₁₁ * u.1 + Q.q₁₂ * u.2)
  transverse u hu := by
    have h := Q.pos_def u hu
    unfold det
    intro h'
    nlinarith
  line_invariant u t _ ht := ⟨t, ht, by
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring⟩

end Brion2D
