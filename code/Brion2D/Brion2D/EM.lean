import Brion2D.ExpEM
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The local Euler–Maclaurin formula for rational polygons

For a rational polygon `P`, a complement map `cm` and any real polynomial `h(x₀, x₁)`,

`∑_{x ∈ P ∩ ℤ²} h(x) = ∫_P h + ∑ᵢ ℓᵢ ∫₀¹ (D(μ_{eᵢ}) h)(vᵢ + s eᵢ) ds + ∑ᵢ (D(μ_{vᵢ}) h)(vᵢ)`

(`Polygon.local_EM`), where `D(μ)` is the constant-coefficient differential operator with symbol
`μ` (`Dop`), `ℓᵢ` is the lattice length of the edge `eᵢ`, so that `ℓᵢ ∫₀¹ g(vᵢ + s eᵢ) ds` is the
integral over the edge for the Lebesgue measure normalised by the lattice `ℤ²`. This is the 2D
case of Berline–Vergne, Theorem 5.2, for an arbitrary complement map.

It is extracted from the exponential identity `Polygon.exp_EM` by comparing the coefficient of
`tᵈ` at every point `ξ = η`, which gives the formula for `h = ⟨η, x⟩ᵈ`, and then using that a
linear functional vanishing on all powers of linear forms vanishes on all polynomials.
-/

open PowerSeries Finset MeasureTheory Set Real

noncomputable section

namespace Brion2D

/-! ## Constant-coefficient differential operators -/

/-- `∂/∂xᵢ` as a linear map. -/
def pdi (i : Fin 2) : A →ₗ[ℝ] A := (MvPolynomial.pderiv i : Derivation ℝ A A)

/-- `∂^α = ∂₀^{α₀} ∂₁^{α₁}`. -/
def pdL (α : Fin 2 →₀ ℕ) : A →ₗ[ℝ] A := pdi 0 ^ (α 0) * pdi 1 ^ (α 1)

/-- The operator `D_N(F) = ∑_{k ≤ N} ∑_{|α| = k} F_α ∂^α` with symbol the graded series `F`,
truncated at order `N`. -/
def DopN (N : ℕ) (F : PS) : A →ₗ[ℝ] A :=
  ∑ k ∈ range (N + 1), ∑ α ∈ (coeff k F).support, (coeff k F).coeff α • pdL α

/-- The differential operator `D(F)` with symbol `F`, applied to a polynomial `h` (only the
terms of order `≤ deg h` matter). -/
def Dop (F : PS) (h : A) : A := DopN h.totalDegree F h

lemma pdi_linG (i : Fin 2) (η : ℝ × ℝ) :
    pdi i (linG η) = MvPolynomial.C (if i = 0 then η.1 else η.2) := by
  fin_cases i <;> simp [pdi, linG, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]

lemma pdi_pow_linG_pow (i : Fin 2) (η : ℝ × ℝ) (m d : ℕ) :
    (pdi i ^ m) (linG η ^ d) =
      ((d.descFactorial m : ℝ) * (if i = 0 then η.1 else η.2) ^ m) • linG η ^ (d - m) := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hD : pdi i (linG η ^ d) = ((d : ℝ) * (if i = 0 then η.1 else η.2)) • linG η ^ (d - 1) := by
      have := (MvPolynomial.pderiv i : Derivation ℝ A A).leibniz_pow (linG η) d
      change pdi i (linG η ^ d) = _ at this
      rw [this]
      change _ • _ • pdi i (linG η) = _
      rw [pdi_linG, smul_eq_mul, mul_comm, MvPolynomial.C_mul', ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
    rw [hD, map_smul, ih, smul_smul]
    rcases d with _ | d
    · simp
    · rw [Nat.succ_descFactorial_succ, show d + 1 - 1 - m = d + 1 - (m + 1) by omega]
      congr 1
      push_cast; ring

lemma pdL_linG_pow (α : Fin 2 →₀ ℕ) (η : ℝ × ℝ) (d : ℕ) :
    pdL α (linG η ^ d) = ((d.descFactorial (α 0 + α 1) : ℝ) * (η.1 ^ α 0 * η.2 ^ α 1)) •
      linG η ^ (d - (α 0 + α 1)) := by
  rw [pdL, Module.End.mul_apply, pdi_pow_linG_pow, map_smul, pdi_pow_linG_pow, smul_smul]
  have hdf : ((d - α 1).descFactorial (α 0) : ℝ) * (d.descFactorial (α 1)) =
      d.descFactorial (α 0 + α 1) := by
    have := Nat.descFactorial_mul_descFactorial (n := d) (k := α 1) (m := α 1 + α 0) (by omega)
    rw [show α 1 + α 0 - α 1 = α 0 by omega, add_comm (α 1)] at this
    exact_mod_cast this
  rw [show d - α 1 - α 0 = d - (α 0 + α 1) by omega]
  congr 1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [← hdf]; ring

/-- `D_N(F) ⟨η, x⟩ᵈ = ∑_{k ≤ N} F_k(η) d!/(d-k)! ⟨η, x⟩^{d-k}`. -/
lemma DopN_linG_pow {F : PS} (hF : Graded F) (N : ℕ) (η : ℝ × ℝ) (d : ℕ) :
    DopN N F (linG η ^ d) = ∑ k ∈ range (N + 1),
      (MvPolynomial.eval (pt η) (coeff k F) * d.descFactorial k) • linG η ^ (d - k) := by
  simp only [DopN, LinearMap.sum_apply, LinearMap.smul_apply]
  refine sum_congr rfl fun k _ => ?_
  have hdeg : ∀ α ∈ (coeff k F).support, α 0 + α 1 = k := fun α hα => by
    have := hF k (MvPolynomial.mem_support_iff.mp hα)
    rwa [weight_fin2] at this
  rw [sum_congr rfl fun α hα => by rw [pdL_linG_pow, hdeg α hα, smul_smul], ← sum_smul]
  congr 1
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine sum_congr rfl fun α _ => ?_
  simp [Fin.prod_univ_two, pt]; ring

lemma eval_smul' (x : Fin 2 → ℝ) (c : ℝ) (g : A) :
    MvPolynomial.eval x (c • g) = c * MvPolynomial.eval x g := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

lemma eval_linG_pow (y η : ℝ × ℝ) (m : ℕ) :
    MvPolynomial.eval (pt y) (linG η ^ m) = dot η y ^ m := by
  rw [map_pow, eval_linG, dot, dot]; ring

/-- Evaluating `D_N(F) ⟨η,x⟩ᵈ` at `y` gives `d!` times the coefficient of `tᵈ` in
`F(tη) e^{t⟨η,y⟩}`. -/
lemma eval_DopN_linG_pow {F : PS} (hF : Graded F) {N d : ℕ} (hd : d ≤ N) (η y : ℝ × ℝ) :
    MvPolynomial.eval (pt y) (DopN N F (linG η ^ d)) =
      d.factorial * coeff d (ev (pt η) F * rescale (dot η y) (exp ℝ)) := by
  rw [DopN_linG_pow hF, map_sum]
  simp only [eval_smul', eval_linG_pow]
  rw [← sum_subset (Finset.range_subset_range.mpr (by omega : d + 1 ≤ N + 1))]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (ev (pt η) F) * coeff j (rescale (dot η y) (exp ℝ))), Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [coeff_rescale, coeff_exp, ev, coeff_map]
    have := Nat.factorial_mul_descFactorial (show k ≤ d by omega)
    have hf : ((d - k).factorial : ℝ) ≠ 0 := by positivity
    have h' : (d.descFactorial k : ℝ) = d.factorial / (d - k).factorial := by
      rw [eq_div_iff hf]; exact_mod_cast (by rw [mul_comm]; exact this)
    rw [h']
    simp; field_simp
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

/-! ## The linear functional -/

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℚ n) (cm : ComplementMap)

/-- The lattice points of `P`. -/
def latPts : Finset Lat := P.finSupp_ind_carrier.toFinset

/-- The lattice points of `P` are exactly the `x ∈ ℤ²` lying in the rational polygon. -/
lemma mem_latPts (x : Lat) : x ∈ P.latPts ↔ toQ x ∈ P.carrier := by
  rw [latPts, Set.Finite.mem_toFinset, Function.mem_support, ind]
  constructor
  · intro h; by_contra h'; exact h (chi_of_not_mem h')
  · intro h; rw [chi_of_mem h]; norm_num

/-- ... equivalently, lying in the real polygon. -/
lemma toQ_mem_carrier_iff (x : Lat) : toQ x ∈ P.carrier ↔ cR x ∈ P.toReal.carrier := by
  have key : ∀ i, P.toReal.L i (cR x) = ((P.L i (toQ x) : ℚ) : ℝ) := by
    intro i
    rw [Polygon.L, Polygon.L, toReal_e, cR, toReal_v, ← castR_sub, det_castR]
  simp only [carrier, Set.mem_setOf_eq, key]
  exact forall_congr' fun i => by exact_mod_cast Iff.rfl

/-- `μ_{vᵢ}` is the unique power series with `t²⟨ξ,a⟩⟨ξ,b⟩ μ_{vᵢ} = Ψᵢ`. -/
lemma muV_unique (i : ZMod n) {μ : PS} (h : P.Psi cm linG i = tl (P.aR i) * tl (P.bR i) * μ) :
    μ = P.muV cm i :=
  mul_left_cancel₀ (mul_ne_zero (tl_ne_zero (P.aR_ne_zero i)) (tl_ne_zero (P.bR_ne_zero i)))
    (h.symm.trans (P.Psi_eq_muV cm i))

/-- The lattice length `ℓᵢ = 1/rᵢ` of the edge `eᵢ`. -/
def len (i : ZMod n) : ℝ := 1 / (P.rq i : ℝ)

/-- The defect of the local Euler–Maclaurin formula at order `N`. -/
def Lfun (N : ℕ) (h : A) : ℝ :=
  ∑ x ∈ P.latPts, MvPolynomial.eval (pt (cR x)) h -
    (∫ y in P.toReal.carrier, MvPolynomial.eval (pt y) h) -
    ∑ i, P.len i * (∫ s in (0 : ℝ)..1,
      MvPolynomial.eval (pt (P.toReal.v i + s • P.toReal.e i)) (DopN N (P.muEG cm i) h)) -
    ∑ i, MvPolynomial.eval (pt (P.toReal.v i)) (DopN N (P.muV cm i) h)

lemma continuous_eval_pt (h : A) : Continuous fun y : ℝ × ℝ => MvPolynomial.eval (pt y) h := by
  have : Continuous fun y : ℝ × ℝ => pt y := by
    apply continuous_pi; intro i; fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (MvPolynomial.continuous_eval h).comp this

lemma integrableOn_carrier (h : A) :
    IntegrableOn (fun y => MvPolynomial.eval (pt y) h) P.toReal.carrier :=
  ((continuous_eval_pt h).continuousOn.integrableOn_compact
    (isCompact_closed_para _ _ _ _)).mono_set P.toReal.carrier_subset_compact

lemma cont_edge (i : ZMod n) (g : A) :
    Continuous fun s : ℝ => MvPolynomial.eval (pt (P.toReal.v i + s • P.toReal.e i)) g :=
  (continuous_eval_pt g).comp (continuous_const.add (continuous_id.smul continuous_const))

lemma Lfun_add (N : ℕ) (h₁ h₂ : A) : P.Lfun cm N (h₁ + h₂) = P.Lfun cm N h₁ + P.Lfun cm N h₂ := by
  simp only [Lfun, map_add, sum_add_distrib]
  rw [integral_add (P.integrableOn_carrier h₁) (P.integrableOn_carrier h₂)]
  have : ∀ i, ∫ s in (0 : ℝ)..1, (MvPolynomial.eval (pt (P.toReal.v i + s • P.toReal.e i))
      (DopN N (P.muEG cm i) h₁) + MvPolynomial.eval (pt (P.toReal.v i + s • P.toReal.e i))
      (DopN N (P.muEG cm i) h₂)) =
      (∫ s in (0 : ℝ)..1, MvPolynomial.eval (pt (P.toReal.v i + s • P.toReal.e i))
        (DopN N (P.muEG cm i) h₁)) +
      ∫ s in (0 : ℝ)..1, MvPolynomial.eval (pt (P.toReal.v i + s • P.toReal.e i))
        (DopN N (P.muEG cm i) h₂) := fun i =>
    intervalIntegral.integral_add ((P.cont_edge i _).intervalIntegrable _ _)
      ((P.cont_edge i _).intervalIntegrable _ _)
  simp only [this, mul_add, sum_add_distrib]
  ring

lemma Lfun_smul (N : ℕ) (c : ℝ) (h : A) : P.Lfun cm N (c • h) = c * P.Lfun cm N h := by
  simp only [Lfun, map_smul, eval_smul']
  rw [integral_const_mul]
  simp only [intervalIntegral.integral_const_mul, ← Finset.mul_sum]
  simp only [mul_left_comm (P.len _) c]
  rw [← Finset.mul_sum]
  ring

lemma Lfun_zero (N : ℕ) : P.Lfun cm N 0 = 0 := by
  have := P.Lfun_smul cm N 0 0
  simpa using this

lemma Lfun_sum {ι : Type*} (N : ℕ) (s : Finset ι) (c : ι → ℝ) (g : ι → A) :
    P.Lfun cm N (∑ j ∈ s, c j • g j) = ∑ j ∈ s, c j * P.Lfun cm N (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P.Lfun_zero cm N
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, P.Lfun_add, P.Lfun_smul, ih]

lemma graded_muEG (j : ZMod n) : Graded (P.muEG cm j) := by
  unfold muEG muE
  apply graded_lscale
  unfold linG
  simpa using (MvPolynomial.isHomogeneous_C _ _).mul (isHomogeneous_lin _ _)

lemma integral_coeff (G : PowerSeries ℝ) (a b : ℝ) (d : ℕ) :
    ∫ s in (0 : ℝ)..1, coeff d (G * rescale (a + b * s) (exp ℝ)) =
      coeff d (G * (rescale a (exp ℝ) * rescale b Fser)) := by
  simp only [coeff_mul (φ := G), coeff_rescale, coeff_exp]
  have hsum := intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := 1)
    (s := antidiagonal d)
    (f := fun p s => coeff p.1 G * ((a + b * s) ^ p.2 * (algebraMap ℚ ℝ) (1 / p.2.factorial)))
    (fun p _ => (continuous_const.mul ((by fun_prop : Continuous fun s : ℝ => (a + b * s) ^ p.2).mul
      continuous_const)).intervalIntegrable _ _)
  try simp only at hsum
  rw [hsum]
  refine sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_const_mul, ← integral_affine_pow, integral_Ico_eq_interval]
  congr 2; funext s; simp [div_eq_mul_inv]

/-- The formula for `h = ⟨η, x⟩ᵈ`. -/
theorem Lfun_linG_pow {N d : ℕ} (hd : d ≤ N) (η : ℝ × ℝ) : P.Lfun cm N (linG η ^ d) = 0 := by
  have H := congrArg (fun F => coeff d (ev (pt η) F)) (P.exp_EM cm)
  simp only [map_add, map_sum, map_mul] at H
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  -- lattice points
  have ha : ∀ x : Lat, MvPolynomial.eval (pt (cR x)) (linG η ^ d) =
      d.factorial * coeff d (ev (pt η) (E (cR x))) := by
    intro x
    rw [eval_linG_pow, ev_E, coeff_rescale, coeff_exp]
    simp; field_simp
  -- the polygon
  have hb : (∫ y in P.toReal.carrier, MvPolynomial.eval (pt y) (linG η ^ d)) =
      d.factorial * coeff d (ev (pt η) (mom (indR P.toReal.carrier))) := by
    rw [ev_mom P.toReal.momInt_indR_carrier, coeff_mk, ← integral_const_mul,
      ← integral_indicator P.toReal.measurableSet_carrier]
    congr 1; funext y
    rw [← indR_mul P.toReal.carrier (fun y => MvPolynomial.eval (pt y) (linG η ^ d))]
    simp only [eval_linG_pow]
    field_simp
  -- the edges
  have hc : ∀ i, P.len i * (∫ s in (0 : ℝ)..1, MvPolynomial.eval
      (pt (P.toReal.v i + s • P.toReal.e i)) (DopN N (P.muEG cm i) (linG η ^ d))) =
      d.factorial * coeff d (ev (pt η) (P.muEG cm i) * ev (pt η) (P.Me i)) := by
    intro i
    simp only [eval_DopN_linG_pow (P.graded_muEG cm i) hd, dot_add, dot_smul,
      intervalIntegral.integral_const_mul]
    rw [show (fun s : ℝ => coeff d (ev (pt η) (P.muEG cm i) *
        rescale (dot η (P.toReal.v i) + s * dot η (P.toReal.e i)) (exp ℝ))) =
        fun s => coeff d (ev (pt η) (P.muEG cm i) *
          rescale (dot η (P.toReal.v i) + dot η (P.toReal.e i) * s) (exp ℝ)) by
      funext s; rw [mul_comm s]]
    rw [integral_coeff, Me]
    simp only [map_mul, ev_C, MvPolynomial.eval_C, ev_E, ev_lscale, eval_linG]
    have : ev (pt η) (P.muEG cm i) * (PowerSeries.C (1 / (P.rq i : ℝ)) *
        rescale (dot η (P.toReal.v i)) (exp ℝ) * rescale (dot η (P.toReal.e i)) Fser) =
        PowerSeries.C (P.len i) * (ev (pt η) (P.muEG cm i) *
          (rescale (dot η (P.toReal.v i)) (exp ℝ) * rescale (dot η (P.toReal.e i)) Fser)) := by
      rw [len]; ring
    rw [this, coeff_C_mul]
    ring
  -- the vertices
  have hd' : ∀ i, MvPolynomial.eval (pt (P.toReal.v i)) (DopN N (P.muV cm i) (linG η ^ d)) =
      d.factorial * coeff d (ev (pt η) (E (P.toReal.v i)) * ev (pt η) (P.muV cm i)) := by
    intro i
    rw [eval_DopN_linG_pow (P.graded_muV cm i) hd, ev_E, mul_comm (rescale _ _)]
  simp only [Lfun, latPts]
  rw [sum_congr rfl fun x _ => ha x, hb, sum_congr rfl fun i _ => hc i,
    sum_congr rfl fun i _ => hd' i, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, H]
  ring

/-- Expansion `⟨η, x⟩ᵈ = ∑ⱼ C(d,j) η₀ʲ η₁ᵈ⁻ʲ x₀ʲ x₁ᵈ⁻ʲ`. -/
lemma linG_pow_expand (η : ℝ × ℝ) (d : ℕ) :
    linG η ^ d = ∑ j ∈ range (d + 1), ((d.choose j : ℝ) * (η.1 ^ j * η.2 ^ (d - j))) •
      (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (d - j) : A) := by
  rw [linG, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [← MvPolynomial.C_mul', mul_pow, mul_pow, ← map_pow, ← map_pow]
  simp only [map_mul, map_natCast]
  ring

/-- The monomial exponent `x₀ʲ x₁ᵏ`. -/
def mexp (j k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 k

lemma X_pow_mul_X_pow (j k : ℕ) :
    (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ k : A) = MvPolynomial.monomial (mexp j k) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    one_mul]; rfl

lemma mexp_inj {j j' d : ℕ} (hj : j ≤ d) (hj' : j' ≤ d) (h : mexp j' (d - j') = mexp j (d - j)) :
    j' = j := by
  have := congrArg (fun f => f 0) h
  simpa [mexp] using this

/-- The formula for the monomials `x₀ʲ x₁ᵈ⁻ʲ`, by the binary-form argument. -/
theorem Lfun_monomial {N d j : ℕ} (hd : d ≤ N) (hj : j ≤ d) :
    P.Lfun cm N (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (d - j)) = 0 := by
  set ℓ : ℕ → ℝ := fun m => P.Lfun cm N (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ (d - m))
  set Q : A := ∑ m ∈ range (d + 1),
    MvPolynomial.C ((d.choose m : ℝ) * ℓ m) * (MvPolynomial.X 0 ^ m * MvPolynomial.X 1 ^ (d - m))
  have hQ : Q = 0 := by
    apply MvPolynomial.funext
    intro x
    have hx : x = pt (x 0, x 1) := by ext i; fin_cases i <;> rfl
    have := P.Lfun_linG_pow cm hd (x 0, x 1)
    rw [linG_pow_expand, P.Lfun_sum] at this
    rw [map_zero, hx]
    simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
    rw [← this]
    refine sum_congr rfl fun m _ => ?_
    simp [pt, ℓ]; ring
  have hcoeff := congrArg (fun p : A => p.coeff (mexp j (d - j))) hQ
  simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, X_pow_mul_X_pow,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcoeff
  rw [sum_eq_single j] at hcoeff
  · simp only [if_true, mul_one] at hcoeff
    have hc : (d.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
    exact (mul_eq_zero.mp hcoeff).resolve_left hc
  · intro m hm hmj
    rw [Finset.mem_range] at hm
    rw [if_neg (fun h => hmj (mexp_inj hj (by omega) h)), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- The defect vanishes on every polynomial of degree `≤ N`. -/
theorem Lfun_eq_zero {N : ℕ} {h : A} (hN : h.totalDegree ≤ N) : P.Lfun cm N h = 0 := by
  have hsum : h = ∑ β ∈ h.support, h.coeff β •
      (MvPolynomial.X 0 ^ β 0 * MvPolynomial.X 1 ^ (β 0 + β 1 - β 0) : A) := by
    conv_lhs => rw [MvPolynomial.as_sum h]
    refine sum_congr rfl fun β _ => ?_
    have hβ : mexp (β 0) (β 1) = β := by ext i; fin_cases i <;> simp [mexp]
    rw [Nat.add_sub_cancel_left, X_pow_mul_X_pow, hβ, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one]
  rw [hsum, P.Lfun_sum]
  refine sum_eq_zero fun β hβ => ?_
  have hdeg : β 0 + β 1 ≤ N := by
    have h1 : β.degree ≤ h.totalDegree := MvPolynomial.le_totalDegree hβ
    rw [degree_fin2] at h1
    omega
  rw [P.Lfun_monomial cm hdeg (by omega), mul_zero]

/-- **The local Euler–Maclaurin formula** for a rational polygon `P` and any complement map
(Berline–Vergne, Theorem 5.2, in dimension 2). For every real polynomial `h`,
`∑_{x ∈ P ∩ ℤ²} h(x) = ∫_P h + ∑ᵢ ℓᵢ ∫₀¹ (D(μ_{eᵢ}) h)(vᵢ + s eᵢ) ds + ∑ᵢ (D(μ_{vᵢ}) h)(vᵢ)`. -/
theorem local_EM (h : A) :
    ∑ x ∈ P.latPts, MvPolynomial.eval (pt (cR x)) h =
      (∫ y in P.toReal.carrier, MvPolynomial.eval (pt y) h) +
      ∑ i, P.len i * (∫ s in (0 : ℝ)..1,
        MvPolynomial.eval (pt (P.toReal.v i + s • P.toReal.e i)) (Dop (P.muEG cm i) h)) +
      ∑ i, MvPolynomial.eval (pt (P.toReal.v i)) (Dop (P.muV cm i) h) := by
  have := P.Lfun_eq_zero cm (le_refl h.totalDegree)
  simp only [Lfun, Dop] at this ⊢
  linarith

end Polygon

end Brion2D
