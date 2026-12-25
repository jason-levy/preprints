import Brion2D.FormalInt

/-!
# The exponential form of the local Euler–Maclaurin formula

We apply the discrete Brion theorem to the lattice-sum valuation with values in
`KK = Frac(A⟦t⟧)` given by `z^m ↦ E(m) = e^{t⟨ξ,m⟩}` (`epsVal`), compute the generating
function of each tangent cone with its primitive edge generators, identify
it with `E(vᵢ) μ_{vᵢ} + μ_{eᵢ} I(ray) + μ_{e_{i-1}} I(ray) + I(Cᵢ)` using `mu_vertex_analytic`,
and sum over the vertices using the formal integral Brion theorem. The result
(`Polygon.exp_EM`) is the identity, in `A⟦t⟧`,

`∑_{x ∈ P ∩ ℤ²} E(x) = M(P) + ∑ᵢ μ_{eᵢ} M(eᵢ) + ∑ᵢ μ_{vᵢ} E(vᵢ)`,

the 2D case of Berline–Vergne, Theorem 4.11(e), with `M(eᵢ)` the lattice-normalised exponential
integral over the edge.
-/

open PowerSeries Finset

noncomputable section

namespace Brion2D

/-! ## From Laurent polynomials to power series -/

/-- `ℤ² → ℝ²`. -/
def cR (x : Lat) : ℝ × ℝ := castR (toQ x)

lemma cR_add (x y : Lat) : cR (x + y) = cR x + cR y :=
  Prod.ext (by simp [cR, castR, toQ]) (by simp [cR, castR, toQ])

lemma cR_zero : cR 0 = 0 := Prod.ext (by simp [cR, castR, toQ]) (by simp [cR, castR, toQ])

/-- `z^m ↦ E(m)`, as a monoid homomorphism. -/
def expHom : Multiplicative Lat →* PS where
  toFun m := E (cR (Multiplicative.toAdd m))
  map_one' := by simp [cR_zero, E_zero]
  map_mul' x y := by simp [cR_add, E_add]

/-- The substitution `ℚ[ℤ²] → A⟦t⟧`, `z^m ↦ e^{t⟨ξ,m⟩}`. -/
def epsHom : LP →ₐ[ℚ] PS := AddMonoidAlgebra.lift ℚ PS Lat expHom

lemma epsHom_single (x : Lat) (c : ℚ) :
    epsHom (AddMonoidAlgebra.single x c) = c • E (cR x) := by
  rw [epsHom, AddMonoidAlgebra.lift_single]; rfl

lemma epsHom_one_sub_zz (v : Lat) : epsHom (1 - zz v) = 1 - E (cR v) := by
  rw [map_sub, map_one, zz, epsHom_single, one_smul]

lemma toLP_eq_sum (f : Lat → ℚ) (hf : FinSupp f) :
    toLP f hf = ∑ x ∈ hf.toFinset, AddMonoidAlgebra.single x (f x) := by
  apply AddMonoidAlgebra.coeff_injective
  ext y
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', coeff_toLP]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · intro hy
    simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hy
    simp [hy]

lemma epsHom_toLP (f : Lat → ℚ) (hf : FinSupp f) :
    epsHom (toLP f hf) = ∑ x ∈ hf.toFinset, (f x : ℚ) • E (cR x) := by
  rw [toLP_eq_sum, map_sum]
  exact sum_congr rfl fun x _ => epsHom_single x (f x)

/-- An indicator-type function: `f x ∈ {0, 1}`. -/
lemma epsHom_toLP_indicator (f : Lat → ℚ) (hf : FinSupp f) (h01 : ∀ x, f x = 0 ∨ f x = 1) :
    epsHom (toLP f hf) = ∑ x ∈ hf.toFinset, E (cR x) := by
  rw [epsHom_toLP]
  refine sum_congr rfl fun x hx => ?_
  rw [Set.Finite.mem_toFinset, Function.mem_support] at hx
  rcases h01 x with h | h
  · exact absurd h hx
  · rw [h, one_smul]

lemma epsHom_zz (v : Lat) : epsHom (zz v) = E (cR v) := by
  rw [zz, epsHom_single, one_smul]

lemma cR_ne_zero {x : Lat} (hx : x ≠ 0) : cR x ≠ 0 := by
  intro h; apply hx
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [cR, castR, toQ] at h1 h2
  exact Prod.ext h1 h2

/-- The lattice-sum valuation with values in `KK`, via `z^m ↦ E(m) = e^{t⟨ξ,m⟩}`. -/
def epsVal : DiffVal Lat ℚ KK :=
  latVal ((algebraMap PS KK).comp epsHom.toRingHom) fun v hv => by
    change algebraMap PS KK (epsHom (1 - zz v)) ≠ 0
    rw [epsHom_one_sub_zz]; exact algebraMap_ne_zero' (one_sub_E_ne_zero (cR_ne_zero hv))

lemma epsVal_T {f : Lat → ℚ} (hf : FinSupp f) (h01 : ∀ x, f x = 0 ∨ f x = 1) :
    epsVal.T f = algebraMap PS KK (∑ x ∈ hf.toFinset, E (cR x)) := by
  rw [epsVal, latVal_T _ _ hf]
  exact congrArg (algebraMap PS KK) (epsHom_toLP_indicator f hf h01)

lemma epsVal_den (a b : Lat) :
    epsVal.den [b, a] = algebraMap PS KK ((1 - E (cR b)) * (1 - E (cR a))) := by
  rw [DiffVal.den_cons, DiffVal.den_cons, DiffVal.den_nil, mul_one, map_mul, map_sub, map_sub,
    map_one]
  change (1 - algebraMap PS KK (epsHom (zz b))) * (1 - algebraMap PS KK (epsHom (zz a))) = _
  rw [epsHom_zz, epsHom_zz]

/-- A field identity used for each vertex. -/
lemma vertex_field {F : Type*} [Field F] {r x y m d p q : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : r = x * y * m + d - y * p - x * q) :
    r / (x * y) = m + d / (x * y) - p / x - q / y := by
  subst h; field_simp

lemma tl_smul (r : ℝ) (m : ℝ × ℝ) : tl (r • m) = PowerSeries.C (MvPolynomial.C r) * tl m := by
  rw [tl, tl, linG_smul, map_mul]; ring

lemma tl_neg (m : ℝ × ℝ) : tl (-m) = -tl m := by
  rw [tl, tl, linG_neg, map_neg]; ring

/-- `lscale ℓ Td * (lscale ℓ exp - 1) = t ℓ`. -/
lemma Td_E_sub_one (m : ℝ × ℝ) : lscale (linG m) Td * (E m - 1) = tl m := by
  have := congrArg (lscale (linG m)) Td_spec
  rw [lscale_mul, lscale_sub, lscale_one] at this
  rw [E, this, tl]
  simp [lscale, rescale_X, mul_comm]

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℚ n) (cm : ComplementMap)

lemma epsVal_cone_prim (i : ZMod n) :
    epsVal.val (ind (P.cone i)) = algebraMap PS KK (∑ x ∈ (P.finSupp_indL i).toFinset, E (cR x)) /
      algebraMap PS KK ((1 - E (P.bR i)) * (1 - E (P.aR i))) := by
  rw [epsVal.val_eq [P.vb i, P.va i] (epsVal.ok_pair (show P.vb i ≠ 0 from neg_ne_zero.mpr (P.pu_ne_zero _))
      (P.pu_ne_zero i)) (by rw [P.diffs_ind_cone_prim i]; exact P.finSupp_indL i),
    P.diffs_ind_cone_prim i, epsVal_T _ (fun x => by unfold indL; split_ifs <;> simp), epsVal_den]
  rfl

/-- Discrete Brion with primitive boxes, in `KK`. -/
theorem brion_KK :
    algebraMap PS KK (∑ x ∈ P.finSupp_ind_carrier.toFinset, E (cR x)) =
      ∑ i, algebraMap PS KK (∑ x ∈ (P.finSupp_indL i).toFinset, E (cR x)) /
        algebraMap PS KK ((1 - E (P.bR i)) * (1 - E (P.aR i))) := by
  rw [← epsVal_T P.finSupp_ind_carrier (fun x => by unfold ind chi; split_ifs <;> simp),
    ← epsVal.val_of_good P.finSupp_ind_carrier]
  exact (P.brion_val _ _).trans (sum_congr rfl fun i _ => P.epsVal_cone_prim i)

/-! ## The vertex functions and the vertex identity -/

/-- The vertex function `μ_{vᵢ}` (a graded power series). -/
def muV (i : ZMod n) : PS := Classical.choose (P.mu_vertex_analytic cm i)

lemma graded_muV (i : ZMod n) : Graded (P.muV cm i) :=
  (Classical.choose_spec (P.mu_vertex_analytic cm i)).1

lemma Psi_eq_muV (i : ZMod n) :
    P.Psi cm linG i = tl (P.aR i) * tl (P.bR i) * P.muV cm i := by
  rw [(Classical.choose_spec (P.mu_vertex_analytic cm i)).2]
  unfold muV
  simp only [tl, map_mul]
  ring

/-- The edge functions in global coordinates. -/
def muEG (j : ZMod n) : PS := P.muE cm linG j

lemma box_sum_E (i : ZMod n) :
    ∑ x ∈ P.boxL i, lscale (linG (castR (toQ x) - castR (P.v i))) (exp ℝ) =
      E (-castR (P.v i)) * ∑ x ∈ (P.finSupp_indL i).toFinset, E (cR x) := by
  rw [Finset.mul_sum, P.toFinset_indL]
  refine sum_congr rfl fun x _ => ?_
  rw [← E_add, sub_eq_add_neg, add_comm]; rfl

/-- The vertex identity in `A⟦t⟧` (cleared denominators). -/
lemma vertex_PS (i : ZMod n) :
    (∑ x ∈ (P.finSupp_indL i).toFinset, E (cR x)) * (tl (P.aR i) * tl (P.bR i)) =
      ((1 - E (P.bR i)) * (1 - E (P.aR i))) *
        (E (castR (P.v i)) * (tl (P.aR i) * tl (P.bR i) * P.muV cm i +
          PowerSeries.C (MvPolynomial.C (P.Dz i : ℝ)) - tl (P.bR i) * P.muEG cm i -
          tl (P.aR i) * P.muEG cm (i - 1))) := by
  have hΨ := P.Psi_eq_muV cm i
  rw [Psi, P.box_sum_E] at hΨ
  set N := ∑ x ∈ (P.finSupp_indL i).toFinset, E (cR x)
  have hTa := Td_E_sub_one (P.aR i)
  have hTb := Td_E_sub_one (P.bR i)
  have hE := E_mul_E_neg (castR (P.v i))
  set Ta := lscale (linG (P.aR i)) Td
  set Tb := lscale (linG (P.bR i)) Td
  set Ea := E (P.aR i)
  set Eb := E (P.bR i)
  set Ev := E (castR (P.v i))
  set Em := E (-castR (P.v i))
  set ta := tl (P.aR i)
  set tb := tl (P.bR i)
  have htb : X * PowerSeries.C (linG (P.bR i)) = tb := rfl
  have hta : X * PowerSeries.C (linG (P.aR i)) = ta := rfl
  rw [htb, hta] at hΨ
  simp only [muEG] at *
  linear_combination ((1 - Eb) * (1 - Ea) * Ev) * hΨ -
    N * (tb + (Tb * (Eb - 1) - tb)) * (1 + (Ev * Em - 1)) * hTa -
    N * ta * (1 + (Ev * Em - 1)) * hTb - N * ta * tb * hE

/-! ## Summing over the vertices -/

lemma toReal_v (i : ZMod n) : P.toReal.v i = castR (P.v i) := rfl

lemma toReal_e (i : ZMod n) : P.toReal.e i = castR (P.e i) := by
  simp only [Polygon.e, toReal_v, castR_sub]

lemma toReal_D (i : ZMod n) : P.toReal.D i = ((det (P.e (i - 1)) (P.e i) : ℚ) : ℝ) := by
  rw [Polygon.D, toReal_e, toReal_e, det_castR]

lemma castR_smul (r : ℚ) (q : ℚ × ℚ) : castR (r • q) = (r : ℝ) • castR q :=
  Prod.ext (by simp [castR]) (by simp [castR])

lemma castR_neg (q : ℚ × ℚ) : castR (-q) = -castR q :=
  Prod.ext (by simp [castR]) (by simp [castR])

lemma aR_eq (i : ZMod n) : P.aR i = (P.rq i : ℝ) • P.toReal.e i := by
  rw [aR, va, P.toQ_pu_eq, castR_smul, toReal_e]

lemma bR_eq (i : ZMod n) : P.bR i = -P.aR (i - 1) := by
  rw [bR, aR, vb, va, toQ_neg, castR_neg]

lemma Dz_eq (i : ZMod n) :
    (P.Dz i : ℝ) = P.rq i * P.rq (i - 1) * P.toReal.D i := by
  rw [toReal_D]
  have : ((P.Dz i : ℤ) : ℚ) = P.rq i * P.rq (i - 1) * det (P.e (i - 1)) (P.e i) := by
    rw [Dz, ← det_toQ, va, vb, toQ_neg, P.toQ_pu_eq, P.toQ_pu_eq]
    det_simp; ring
  exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) this

/-- The lattice-normalised exponential integral over the edge `[vᵢ, v_{i+1}]`:
`M(eᵢ) = ℓᵢ E(vᵢ) F(t⟨ξ,eᵢ⟩)`, where `ℓᵢ = 1/rᵢ` is the lattice length of `eᵢ = ℓᵢ uᵢ`. -/
def Me (i : ZMod n) : PS :=
  PowerSeries.C (MvPolynomial.C (1 / (P.rq i : ℝ))) * E (P.toReal.v i) *
    lscale (linG (P.toReal.e i)) Fser

lemma Me_mul_tl (i : ZMod n) :
    P.Me i * tl (P.aR i) = E (P.toReal.v (i + 1)) - E (P.toReal.v i) := by
  have hr : (P.rq i : ℝ) ≠ 0 := by exact_mod_cast (P.rq_pos i).ne'
  have hv : P.toReal.v (i + 1) = P.toReal.v i + P.toReal.e i := by
    rw [Polygon.e]; abel
  rw [P.aR_eq, tl_smul, hv, E_add, Me]
  have h1 := E_sub_one (P.toReal.e i)
  have hC : PowerSeries.C (MvPolynomial.C (1 / (P.rq i : ℝ))) *
      PowerSeries.C (MvPolynomial.C ((P.rq i : ℝ))) = (1 : PS) := by
    rw [← map_mul, ← map_mul, one_div_mul_cancel hr, map_one, map_one]
  linear_combination (-E (P.toReal.v i)) * h1 +
    (E (P.toReal.v i) * lscale (linG (P.toReal.e i)) Fser * tl (P.toReal.e i)) * hC

lemma aR_ne_zero (i : ZMod n) : P.aR i ≠ 0 := by
  rw [P.aR_eq]
  exact smul_ne_zero (by exact_mod_cast (P.rq_pos i).ne') (P.toReal.e_ne_zero i)

lemma bR_ne_zero (i : ZMod n) : P.bR i ≠ 0 := by
  rw [P.bR_eq]; exact neg_ne_zero.mpr (P.aR_ne_zero _)

/-- The vertex identity in `KK`: the cone generating function at `vᵢ`, split into its vertex,
edge and cone-integral parts. -/
lemma vertex_KK (i : ZMod n) : algebraMap PS KK (∑ x ∈ (P.finSupp_indL i).toFinset, E (cR x)) /
    algebraMap PS KK ((1 - E (P.bR i)) * (1 - E (P.aR i))) =
    algebraMap PS KK (E (P.toReal.v i) * P.muV cm i) +
      algebraMap PS KK (PowerSeries.C (MvPolynomial.C (P.Dz i : ℝ)) * E (P.toReal.v i)) /
        (algebraMap PS KK (tl (P.aR i)) * algebraMap PS KK (tl (P.bR i))) -
      algebraMap PS KK (E (P.toReal.v i) * P.muEG cm i) / algebraMap PS KK (tl (P.aR i)) -
      algebraMap PS KK (E (P.toReal.v i) * P.muEG cm (i - 1)) /
        algebraMap PS KK (tl (P.bR i)) := by
  have ha := P.aR_ne_zero i
  have hb := P.bR_ne_zero i
  set R := tl (P.aR i) * tl (P.bR i) * P.muV cm i +
    PowerSeries.C (MvPolynomial.C (P.Dz i : ℝ)) - tl (P.bR i) * P.muEG cm i -
    tl (P.aR i) * P.muEG cm (i - 1) with hR
  have key : algebraMap PS KK (∑ x ∈ (P.finSupp_indL i).toFinset, E (cR x)) /
      algebraMap PS KK ((1 - E (P.bR i)) * (1 - E (P.aR i))) =
      algebraMap PS KK (E (castR (P.v i)) * R) /
        algebraMap PS KK (tl (P.aR i) * tl (P.bR i)) :=
    div_eq_div_of_mul (mul_ne_zero (one_sub_E_ne_zero hb) (one_sub_E_ne_zero ha))
      (mul_ne_zero (tl_ne_zero ha) (tl_ne_zero hb)) (by rw [P.vertex_PS cm i]; ring)
  rw [key, map_mul (algebraMap PS KK) (tl (P.aR i))]
  apply vertex_field (algebraMap_ne_zero' (tl_ne_zero ha)) (algebraMap_ne_zero' (tl_ne_zero hb))
  have e : E (castR (P.v i)) * R = tl (P.aR i) * tl (P.bR i) * (E (P.toReal.v i) * P.muV cm i) +
      PowerSeries.C (MvPolynomial.C (P.Dz i : ℝ)) * E (P.toReal.v i) -
      tl (P.bR i) * (E (P.toReal.v i) * P.muEG cm i) -
      tl (P.aR i) * (E (P.toReal.v i) * P.muEG cm (i - 1)) := by
    rw [hR, toReal_v]; ring
  rw [e]
  simp only [map_add, map_sub, map_mul]

/-- **The exponential local Euler–Maclaurin formula** (Berline–Vergne, Thm. 4.11(e), in
dimension 2, for any complement map), as an identity in `A⟦t⟧`:
`∑_{x ∈ P ∩ ℤ²} E(x) = M(P) + ∑ᵢ μ_{eᵢ} M(eᵢ) + ∑ᵢ μ_{vᵢ} E(vᵢ)`. -/
theorem exp_EM :
    ∑ x ∈ P.finSupp_ind_carrier.toFinset, E (cR x) =
      mom (indR P.toReal.carrier) + ∑ i, P.muEG cm i * P.Me i +
        ∑ i, E (P.toReal.v i) * P.muV cm i := by
  apply IsFractionRing.injective PS KK
  rw [P.brion_KK, map_add, map_add, map_sum, map_sum, P.toReal.mom_brion]
  simp only [P.vertex_KK cm, sum_add_distrib, sum_sub_distrib]
  -- the cone terms give `M(P)`
  have hcone : ∀ i, algebraMap PS KK (PowerSeries.C (MvPolynomial.C (P.Dz i : ℝ)) *
      E (P.toReal.v i)) / (algebraMap PS KK (tl (P.aR i)) * algebraMap PS KK (tl (P.bR i))) =
      algebraMap PS KK (PowerSeries.C (MvPolynomial.C (P.toReal.D i)) * E (P.toReal.v i)) /
        algebraMap PS KK (tl (P.toReal.e i) * tl (-P.toReal.e (i - 1))) := by
    intro i
    rw [← map_mul]
    apply div_eq_div_of_mul
    · exact mul_ne_zero (tl_ne_zero (P.aR_ne_zero i)) (tl_ne_zero (P.bR_ne_zero i))
    · exact mul_ne_zero (tl_ne_zero (P.toReal.e_ne_zero i))
        (tl_ne_zero (neg_ne_zero.mpr (P.toReal.e_ne_zero _)))
    · rw [P.bR_eq, P.aR_eq, P.aR_eq, P.Dz_eq]
      simp only [tl_neg, tl_smul, map_mul]
      ring
  simp only [hcone]
  -- the edge terms give `∑ μ_e M(e)`
  have hshift : ∑ i, algebraMap PS KK (E (P.toReal.v i) * P.muEG cm (i - 1)) /
      algebraMap PS KK (tl (P.bR i)) =
      -∑ i, algebraMap PS KK (E (P.toReal.v (i + 1)) * P.muEG cm i) /
        algebraMap PS KK (tl (P.aR i)) := by
    rw [← sum_shift (fun i => algebraMap PS KK (E (P.toReal.v i) * P.muEG cm (i - 1)) /
      algebraMap PS KK (tl (P.bR i))), ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [add_sub_cancel_right, P.bR_eq, tl_neg, map_neg, div_neg]
  rw [hshift]
  have hedge : ∀ i, algebraMap PS KK (E (P.toReal.v (i + 1)) * P.muEG cm i) /
      algebraMap PS KK (tl (P.aR i)) - algebraMap PS KK (E (P.toReal.v i) * P.muEG cm i) /
      algebraMap PS KK (tl (P.aR i)) = algebraMap PS KK (P.muEG cm i * P.Me i) := by
    intro i
    have ha := P.aR_ne_zero i
    rw [← sub_div, ← map_sub, eq_comm, eq_div_iff (algebraMap_ne_zero' (tl_ne_zero ha)),
      ← map_mul]
    congr 1
    rw [mul_assoc, P.Me_mul_tl]; ring
  rw [show ∀ (a b c d : KK), a + c - b - -d = a + c + (d - b) from fun a b c d => by ring,
    ← sum_sub_distrib]
  simp only [hedge]
  ring

end Polygon

end Brion2D
