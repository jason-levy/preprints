# Brion2D

Lean 4 / Mathlib formalization of Brion's theorem for rational polygons in the plane,
first step towards the 2D local Euler–Maclaurin formula of Berline–Vergne
(with arbitrary complement maps).

Build: `lake build` (toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib commit pinned in
`lakefile.toml`).

* `Brion2D/Polygon.lean`  – rational polygons, tangent cones, Brianchon–Gram identity
* `Brion2D/GenFun.lean`   – rational generating functions of functions on ℤ² (in ℚ(z₁,z₂))
* `Brion2D/Brion.lean`    – Brion's theorem `Polygon.brion`, explicit form `Polygon.brion_explicit`
* `Brion2D/Complement.lean` – complement maps in 2D, and the scalar-product special case
* `Brion2D/Example.lean`  – the rational triangle of Berline–Vergne, Example 7.4
