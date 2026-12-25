import Brion2D.ImportsFormal
import Brion2D.Polygon

/-!
# Graded power series and the residue lemma

To handle functions of `ξ ∈ ℝ²` near `0` (exponentials `e^{⟨ξ,m⟩}`, Bernoulli-type series,
the functions `μ`) formally, we use power series in an auxiliary variable `t` whose
coefficients are polynomials in `ξ`:

`PS = A⟦t⟧`, `A = ℝ[ξ₀, ξ₁]`.

A two-variable power series `Σ_α c_α ξ^α` is encoded as `Σ_k t^k (Σ_{|α|=k} c_α ξ^α)`; this is
the condition `Graded`: the coefficient of `t^k` is homogeneous of degree `k`. Substituting a
point `ξ = x` (`ev x : PS →+* ℝ⟦t⟧`) gives the restriction to the line `ℝ x`.

The main results:
* `Bser τ`, the series `e^{τy}/(1 - e^y) + 1/y` (the function `μ` of a half-line), with its
  characteristic identity `Bser_spec`;
* `residue_1d`: the one-dimensional identity behind the vanishing of residues;
* `exists_graded_quotient`: a graded series vanishing on both coordinate axes is divisible by
  `t² ξ₀ ξ₁`, with graded quotient.
-/

open PowerSeries Finset

noncomputable section

namespace Brion2D

/-- Polynomials in `ξ = (ξ₀, ξ₁)`. -/
abbrev A := MvPolynomial (Fin 2) ℝ

/-- Power series in `t` over `A`. -/
abbrev PS := PowerSeries A

/-- Its fraction field. -/
abbrev KK := FractionRing PS

/-- The coefficient of `t^k` is homogeneous of degree `k` in `ξ`. -/
def Graded (F : PS) : Prop := ∀ k, (coeff k F).IsHomogeneous k

lemma Graded.add {F G : PS} (hF : Graded F) (hG : Graded G) : Graded (F + G) := fun k => by
  rw [map_add]; exact (hF k).add (hG k)

lemma Graded.neg {F : PS} (hF : Graded F) : Graded (-F) := fun k => by
  rw [map_neg]; exact (hF k).neg

lemma Graded.sub {F G : PS} (hF : Graded F) (hG : Graded G) : Graded (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

lemma Graded.mul {F G : PS} (hF : Graded F) (hG : Graded G) : Graded (F * G) := fun k => by
  rw [coeff_mul]
  apply MvPolynomial.IsHomogeneous.sum
  intro p hp
  rw [mem_antidiagonal] at hp
  rw [← hp]
  exact (hF p.1).mul (hG p.2)

lemma graded_C (r : ℝ) : Graded (PowerSeries.C (MvPolynomial.C r)) := fun k => by
  rw [coeff_C]
  split_ifs with h
  · subst h; exact MvPolynomial.isHomogeneous_C _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma graded_X_mul {ℓ : A} (hℓ : ℓ.IsHomogeneous 1) {F : PS} (hF : Graded F) :
    Graded (X * PowerSeries.C ℓ * F) := fun k => by
  rcases k with _ | k
  · rw [mul_assoc, coeff_zero_X_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [mul_assoc, coeff_succ_X_mul, coeff_C_mul, add_comm]
    exact hℓ.mul (hF k)

/-- `lscale ℓ g = g(t ℓ)` for a real power series `g`. -/
def lscale (ℓ : A) (g : PowerSeries ℝ) : PS :=
  rescale ℓ (PowerSeries.map (algebraMap ℝ A) g)

lemma coeff_lscale (ℓ : A) (g : PowerSeries ℝ) (k : ℕ) :
    coeff k (lscale ℓ g) = ℓ ^ k * MvPolynomial.C (coeff k g) := by
  simp [lscale, coeff_rescale, coeff_map]

lemma graded_lscale {ℓ : A} (hℓ : ℓ.IsHomogeneous 1) (g : PowerSeries ℝ) :
    Graded (lscale ℓ g) := fun k => by
  rw [coeff_lscale]
  simpa using (hℓ.pow k).mul (MvPolynomial.isHomogeneous_C _ (coeff k g))

lemma lscale_mul (ℓ : A) (g h : PowerSeries ℝ) :
    lscale ℓ (g * h) = lscale ℓ g * lscale ℓ h := by
  simp [lscale, map_mul]

lemma lscale_sub (ℓ : A) (g h : PowerSeries ℝ) :
    lscale ℓ (g - h) = lscale ℓ g - lscale ℓ h := by
  simp [lscale, map_sub]

lemma lscale_one (ℓ : A) : lscale ℓ 1 = 1 := by
  simp [lscale]

lemma lscale_exp_mul (ℓ ℓ' : A) :
    lscale ℓ (exp ℝ) * lscale ℓ' (exp ℝ) = lscale (ℓ + ℓ') (exp ℝ) := by
  simp only [lscale, map_exp]
  exact exp_mul_exp_eq_exp_add ℓ ℓ'

lemma lscale_zero_exp : lscale 0 (exp ℝ) = 1 := by
  simp [lscale, map_exp, rescale_zero, constantCoeff_exp]

/-- Substituting the point `x` for `ξ`. -/
def ev (x : Fin 2 → ℝ) : PS →+* PowerSeries ℝ := PowerSeries.map (MvPolynomial.eval x)

lemma ev_lscale (x : Fin 2 → ℝ) (ℓ : A) (g : PowerSeries ℝ) :
    ev x (lscale ℓ g) = rescale (MvPolynomial.eval x ℓ) g := by
  ext k
  simp [ev, lscale, coeff_map, coeff_rescale]

lemma ev_C (x : Fin 2 → ℝ) (ℓ : A) :
    ev x (PowerSeries.C ℓ) = PowerSeries.C (MvPolynomial.eval x ℓ) := by
  ext k; simp [ev, coeff_C]

lemma ev_X (x : Fin 2 → ℝ) : ev x X = X := by
  simp [ev]

/-! ## Bernoulli series -/

/-- The power series of `e^{τy}/(1 - e^y) + 1/y = -∑ₙ b_{n+1}(τ) yⁿ/(n+1)!`: the function `μ`
of the half-line `-τ + ℝ₊ ⊆ ℝ` with lattice `ℤ`. -/
def Bser (τ : ℝ) : PowerSeries ℝ :=
  mk fun n => -(Polynomial.aeval τ (Polynomial.bernoulli (n + 1))) / (n + 1).factorial

/-- `(1 - y B_τ(y)) (e^y - 1) = y e^{τy}`, i.e. `B_τ(y) = e^{τy}/(1 - e^y) + 1/y`. -/
theorem Bser_spec (τ : ℝ) :
    (1 - X * Bser τ) * (exp ℝ - 1) = X * rescale τ (exp ℝ) := by
  rw [← Polynomial.bernoulli_generating_function τ]
  congr 1
  ext n
  rcases n with _ | n
  · simp [Bser]
  · rw [map_sub, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero n), zero_sub, coeff_mk,
      Bser, coeff_mk]
    simp only [map_smul, Polynomial.aeval_smul]
    rw [Rat.smul_def]
    push_cast
    field_simp

/-! The first two coefficients of `B_τ`: `B_τ(0) = ½ - τ` and `B_τ'(0) = -B₂(τ)/2`. -/

lemma coeff_zero_Bser (τ : ℝ) : coeff 0 (Bser τ) = 1 / 2 - τ := by
  simp [Bser, Polynomial.bernoulli_one]

lemma coeff_one_Bser (τ : ℝ) : coeff 1 (Bser τ) = -(τ ^ 2 - τ + 1 / 6) / 2 := by
  simp [Bser, Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_one, Nat.choose]
  norm_num
  ring

/-- The Todd series `y / (e^y - 1) = ∑ Bₙ yⁿ/n!`. -/
def Td : PowerSeries ℝ := bernoulliPowerSeries ℝ

theorem Td_spec : Td * (exp ℝ - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℝ

lemma exp_sub_one_ne_zero {c : ℝ} (hc : c ≠ 0) : rescale c (exp ℝ) - 1 ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp [coeff_rescale, coeff_exp] at this
  exact hc this

/-- The one-dimensional identity behind the vanishing of residues: for an integer `D > 0`,
`(∑_{j<D} e^{(τ+j)t}) · Td(D t) = D (1 - t B_τ(t))`. -/
theorem residue_1d (τ : ℝ) (D : ℕ) (hD : 0 < D) :
    (∑ j ∈ range D, rescale (τ + j) (exp ℝ)) * rescale (D : ℝ) Td =
      PowerSeries.C (D : ℝ) * (1 - X * Bser τ) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h1 : rescale (D : ℝ) (exp ℝ) - 1 ≠ 0 := exp_sub_one_ne_zero hD'
  have h2 : exp ℝ - 1 ≠ 0 := by
    simpa [rescale_one] using exp_sub_one_ne_zero (c := 1) one_ne_zero
  -- the geometric sum
  have geom : (∑ j ∈ range D, rescale (τ + j) (exp ℝ)) * (exp ℝ - 1) =
      rescale τ (exp ℝ) * (rescale (D : ℝ) (exp ℝ) - 1) := by
    have e : ∀ j : ℕ, rescale (τ + j) (exp ℝ) * (exp ℝ - 1) =
        rescale (τ + (j + 1 : ℕ)) (exp ℝ) - rescale (τ + j) (exp ℝ) := by
      intro j
      rw [mul_sub, mul_one]
      congr 1
      calc rescale (τ + j) (exp ℝ) * exp ℝ
          = rescale (τ + j) (exp ℝ) * rescale (1 : ℝ) (exp ℝ) := by
            rw [rescale_one, RingHom.id_apply]
        _ = rescale (τ + j + 1) (exp ℝ) := exp_mul_exp_eq_exp_add _ _
        _ = _ := by push_cast; ring_nf
    rw [sum_mul, sum_congr rfl fun j _ => e j, sum_range_sub (fun j => rescale (τ + j) (exp ℝ))]
    rw [mul_sub, mul_one, exp_mul_exp_eq_exp_add]
    simp
  have hTd : rescale (D : ℝ) Td * (rescale (D : ℝ) (exp ℝ) - 1) =
      PowerSeries.C (D : ℝ) * X := by
    have := congrArg (rescale (D : ℝ)) Td_spec
    rw [map_mul, map_sub, map_one, rescale_X] at this
    exact this
  apply mul_right_cancel₀ (mul_ne_zero h1 h2)
  calc (∑ j ∈ range D, rescale (τ + j) (exp ℝ)) * rescale (D : ℝ) Td *
        ((rescale (D : ℝ) (exp ℝ) - 1) * (exp ℝ - 1))
      = ((∑ j ∈ range D, rescale (τ + j) (exp ℝ)) * (exp ℝ - 1)) *
          (rescale (D : ℝ) Td * (rescale (D : ℝ) (exp ℝ) - 1)) := by ring
    _ = rescale τ (exp ℝ) * (rescale (D : ℝ) (exp ℝ) - 1) * (PowerSeries.C (D : ℝ) * X) := by
        rw [geom, hTd]
    _ = PowerSeries.C (D : ℝ) * ((1 - X * Bser τ) * (exp ℝ - 1)) *
          (rescale (D : ℝ) (exp ℝ) - 1) := by
        rw [Bser_spec]; ring
    _ = _ := by ring

/-! ## Divisibility by `ξ₀ ξ₁` -/

/-- The monomial exponent of `ξ₀ ξ₁`. -/
def s11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

lemma monomial_s11 : MvPolynomial.monomial s11 (1 : ℝ) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  rw [s11, ← mul_one (1 : ℝ), ← MvPolynomial.monomial_mul]; rfl

lemma degree_fin2 (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

lemma weight_fin2 (d : Fin 2 →₀ ℕ) : Finsupp.weight 1 d = d 0 + d 1 := by
  rw [← degree_fin2, Finsupp.degree_eq_weight_one]; rfl

/-- For `P` homogeneous of degree `k`, `P(0, c) = coeff_{(0,k)}(P) c^k`. -/
lemma eval_axis1 {P : A} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℝ) :
    MvPolynomial.eval ![0, c] P = P.coeff (Finsupp.single 1 k) * c ^ k := by
  rw [MvPolynomial.eval_eq', sum_eq_single (Finsupp.single 1 k)]
  · simp [Fin.prod_univ_two]
  · intro d hd hne
    have hdeg : d 0 + d 1 = k := by
      rw [← weight_fin2]; exact hP (MvPolynomial.mem_support_iff.mp hd)
    rw [Fin.prod_univ_two]
    have h0 : d 0 ≠ 0 := by
      intro h0
      apply hne
      ext i
      fin_cases i <;> simp [h0] <;> omega
    simp [zero_pow h0]
  · intro h
    rw [MvPolynomial.notMem_support_iff.mp h, zero_mul]

lemma eval_axis0 {P : A} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℝ) :
    MvPolynomial.eval ![c, 0] P = P.coeff (Finsupp.single 0 k) * c ^ k := by
  rw [MvPolynomial.eval_eq', sum_eq_single (Finsupp.single 0 k)]
  · simp [Fin.prod_univ_two]
  · intro d hd hne
    have hdeg : d 0 + d 1 = k := by
      rw [← weight_fin2]; exact hP (MvPolynomial.mem_support_iff.mp hd)
    rw [Fin.prod_univ_two]
    have h1 : d 1 ≠ 0 := by
      intro h1
      apply hne
      ext i
      fin_cases i <;> simp [h1] <;> omega
    simp [zero_pow h1]
  · intro h
    rw [MvPolynomial.notMem_support_iff.mp h, zero_mul]

/-- A homogeneous polynomial vanishing at a nonzero point of each coordinate axis is divisible
by `ξ₀ ξ₁`. -/
theorem eq_XY_mul_div {P : A} {k : ℕ} (hP : P.IsHomogeneous k) {c₀ c₁ : ℝ} (h₀ : c₀ ≠ 0)
    (h₁ : c₁ ≠ 0) (e₀ : MvPolynomial.eval ![c₀, 0] P = 0)
    (e₁ : MvPolynomial.eval ![0, c₁] P = 0) :
    P = MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.divMonomial (P) s11) := by
  have z0 : P.coeff (Finsupp.single 0 k) = 0 := by
    rw [eval_axis0 hP] at e₀
    exact (mul_eq_zero.mp e₀).resolve_right (pow_ne_zero _ h₀)
  have z1 : P.coeff (Finsupp.single 1 k) = 0 := by
    rw [eval_axis1 hP] at e₁
    exact (mul_eq_zero.mp e₁).resolve_right (pow_ne_zero _ h₁)
  have hmod : MvPolynomial.modMonomial (P) s11 = 0 := by
    ext m
    rw [MvPolynomial.coeff_zero]
    by_cases hm : s11 ≤ m
    · exact MvPolynomial.coeff_modMonomial_of_le _ hm
    · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm]
      by_cases hdeg : m.degree = k
      · rw [degree_fin2] at hdeg
        have : m 0 = 0 ∨ m 1 = 0 := by
          by_contra H
          push_neg at H
          apply hm
          intro i
          fin_cases i <;> simp [s11] <;> omega
        rcases this with h | h
        · have : m = Finsupp.single 1 k := by
            ext i; fin_cases i <;> simp [h] <;> omega
          rw [this, z1]; rfl
        · have : m = Finsupp.single 0 k := by
            ext i; fin_cases i <;> simp [h] <;> omega
          rw [this, z0]; rfl
      · exact hP.coeff_eq_zero hdeg
  have := MvPolynomial.divMonomial_add_modMonomial P s11
  rw [hmod, add_zero, monomial_s11] at this
  exact this.symm

lemma isHomogeneous_divMonomial_s11 {P : A} {k : ℕ} (hP : P.IsHomogeneous (k + 2)) :
    (MvPolynomial.divMonomial (P) s11).IsHomogeneous k := by
  intro m hm
  rw [MvPolynomial.coeff_divMonomial] at hm
  have := hP hm
  rw [weight_fin2] at this
  rw [weight_fin2]
  simp [s11] at this
  omega

/-- **Division by `t² ξ₀ ξ₁`.** A graded series vanishing (as a series in `t`) on a nonzero point
of each coordinate axis is `t² ξ₀ ξ₁` times a graded series. -/
theorem exists_graded_quotient {Ψ : PS} (hΨ : Graded Ψ) {c₀ c₁ : ℝ} (h₀ : c₀ ≠ 0)
    (h₁ : c₁ ≠ 0) (e₀ : ev ![c₀, 0] Ψ = 0) (e₁ : ev ![0, c₁] Ψ = 0) :
    ∃ Q : PS, Graded Q ∧
      Ψ = X ^ 2 * PowerSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1) * Q := by
  have ev0 : ∀ k, MvPolynomial.eval ![c₀, 0] (coeff k Ψ) = 0 := fun k => by
    have := congrArg (coeff k) e₀; simpa [ev, coeff_map] using this
  have ev1 : ∀ k, MvPolynomial.eval ![0, c₁] (coeff k Ψ) = 0 := fun k => by
    have := congrArg (coeff k) e₁; simpa [ev, coeff_map] using this
  have key : ∀ k, coeff k Ψ =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.divMonomial (coeff k Ψ) s11) := fun k =>
    eq_XY_mul_div (hΨ k) h₀ h₁ (ev0 k) (ev1 k)
  have small : ∀ k, k < 2 → coeff k Ψ = 0 := by
    intro k hk
    rw [key k]
    have : MvPolynomial.divMonomial (coeff k Ψ) s11 = 0 := by
      ext m
      rw [MvPolynomial.coeff_divMonomial, MvPolynomial.coeff_zero]
      apply (hΨ k).coeff_eq_zero
      rw [map_add, degree_fin2 s11]
      simp [s11]; omega
    rw [this, mul_zero]
  refine ⟨mk fun k => MvPolynomial.divMonomial (coeff (k + 2) Ψ) s11, fun k => ?_, ?_⟩
  · rw [coeff_mk]; exact isHomogeneous_divMonomial_s11 (hΨ (k + 2))
  · refine PowerSeries.ext fun k => ?_
    rw [mul_comm (X ^ 2), mul_assoc, coeff_C_mul]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · rw [coeff_X_pow_mul', if_neg (by omega), mul_zero, small k hk]
    · rw [coeff_X_pow_mul', if_pos hk, coeff_mk, Nat.sub_add_cancel hk]
      exact key k

end Brion2D
