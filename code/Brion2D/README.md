# Brion2D

Lean 4 / Mathlib formalization of Brion's theorem for rational polygons in the plane,
and of the 2D local Euler–Maclaurin formula of Berline–Vergne (with arbitrary complement maps),
with Pick's theorem as a consequence of `∑ᵥ μᵥ = 1`.

Build: `lake build` (toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib commit pinned in
`lakefile.toml`).

* `Brion2D/Polygon.lean`  – convex polygons over any ordered field, tangent cones, Brianchon–Gram identity
* `Brion2D/DiffVal.lean`  – difference operators; one abstract difference-operator valuation
  (`DiffVal`) with its extension `val`, and the abstract Brion theorem `DiffVal.val_brion`
* `Brion2D/GenFun.lean`   – Laurent polynomials; lattice-sum valuations `latVal φ`; `genFun` in ℚ(z₁,z₂)
* `Brion2D/Brion.lean`    – integer lattice data (primitive vectors, primitive boxes, `box_sum`);
  Brion's theorem `Polygon.brion` (any lattice-sum valuation: `brion_val`), explicit form `brion_explicit`
* `Brion2D/RealPolygon.lean` – real polygons: pairing, parallelograms, tangent cones and their
  fundamental boxes (used by the formal integral Brion theorem)
* `Brion2D/Formal.lean` – graded power series `A⟦t⟧`, `A = ℝ[ξ₀,ξ₁]`; Bernoulli/Todd series;
  the 1-D residue identity; division by `t² ξ₀ ξ₁`
* `Brion2D/Mu.lean` – edge and vertex functions `μ` for any complement map; analyticity of the
  vertex `μ` (`Polygon.mu_vertex_analytic`)
* `Brion2D/FormalInt.lean` – moment series, formal integral Brion `Polygon.mom_brion`
* `Brion2D/ExpEM.lean` – exponential local Euler–Maclaurin `Polygon.exp_EM`
* `Brion2D/EM.lean` – the local Euler–Maclaurin formula `Polygon.local_EM`
* `Brion2D/Pick.lean` – `μ` of lattice cones at the origin, the subdivision and half-plane identities
  (`muK_subdiv`, `muK_halfPlane`), `∑ᵢ μ_{vᵢ} = 1` for lattice polygons (`Polygon.sum_muV`), and
  Pick's theorem through any complement map (`Polygon.pick_of_cm`)
* `Brion2D/Boundary.lean` – boundary lattice points: `#(∂P ∩ ℤ²) = ∑ᵢ ℓᵢ` (`Polygon.card_bdPts`) and
  `#(P ∩ ℤ²) = Area + #(∂P ∩ ℤ²)/2 + 1` (`Polygon.pick_boundary_of_cm`, `Polygon.pick_boundary`)
* `Brion2D/Unimodular.lean` – the closed form of `μ_v` at a unimodular vertex (Berline–Vergne,
  formulas (25)–(26) of arXiv v3): `Polygon.muV_unimodular`, its denominator-free form
  `Polygon.muV_unimodular_PS`, and the constant term `Polygon.constCoeff_muV_unimodular`
  (any complement map) / `Polygon.constCoeff_muV_ofScalarProduct` (orthogonal complement)
* `docs/Brion2D-writeup.pdf`, `docs/Brion2D-writeup.tex` – write-up with the verbatim Lean statements;
  `docs/src/` – its generator (`template.tex`, `extract.py`, `gen.py`, `checks.txt`): run
  `extract.py` with the declaration names, then `gen.py`, then `xelatex` twice
* `Brion2D/Complement.lean` – complement maps in 2D, and the scalar-product special case
* `Brion2D/Example.lean`  – the rational triangle of Berline–Vergne, Example 7.4
