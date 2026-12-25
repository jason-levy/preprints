import Brion2D.Pick

/-!
# The Berline–Vergne formula for a unimodular vertex

At a vertex `vᵢ` whose tangent cone is *unimodular* (the primitive edge vectors `a = uᵢ` and
`b = -uᵢ₋₁` form a basis of `ℤ²`, i.e. `det(a, b) = 1`) the vertex function `μ_{vᵢ}` has a closed
form, formula (25) of Berline–Vergne, *Local Euler–Maclaurin formula for polytopes* (equation
numbers of arXiv:math/0507256v3):

`μ = e^{τ₁ y_a + τ₂ y_b} / ((1 - e^{y_a})(1 - e^{y_b})) + μ_{eᵢ}/y_a + μ_{eᵢ₋₁}/y_b - 1/(y_a y_b)`,

where `y_c = t⟨ξ, c⟩`, `τ₁ = τᵢ₋₁`, `τ₂ = τᵢ` are the fractional offsets of the vertex
(`vᵢ = s₁ a + s₂ b`, `τ = ⌈s⌉ - s`) and `μ_e = B_τ(h_e)` are the edge functions
(`Polygon.muV_unimodular`). Writing the first term with the half-line series `B_τ`
(`Bser_KK`) turns this into a formula without denominators (`Polygon.muV_unimodular_PS`):

`y_a y_b μ = y_a y_b B_{τ₁}(y_a) B_{τ₂}(y_b) + y_b (B_{τ₂}(h_a) - B_{τ₂}(y_b)) + y_a (B_{τ₁}(h_b) - B_{τ₁}(y_a))`,

and its coefficient of `t²` is the constant term, formula (26) (`Polygon.coeff_muV_unimodular`):

`μ(0) = (½ - τ₁)(½ - τ₂) + κ_a b(τ₂) + κ_b b(τ₁)`, with `b(τ) = -B₂(τ)/2`,

where `h_a = ⟨ξ, b⟩ + κ_a ⟨ξ, a⟩` and `h_b = ⟨ξ, a⟩ + κ_b ⟨ξ, b⟩` define `κ_a`, `κ_b` from the
complement map. For the Berline–Vergne complement of a scalar product `Q`,
`κ_a = -Q(a,b)/Q(a,a)` and `κ_b = -Q(a,b)/Q(b,b)` (`Polygon.kappa_ofScalarProduct`).
-/

open PowerSeries Finset

noncomputable section

namespace Brion2D

/-! ## Coefficients of products with `t⟨ξ, m⟩` -/

lemma coeff_succ_tl_mul (m : ℝ × ℝ) (F : PS) (k : ℕ) :
    coeff (k + 1) (tl m * F) = linG m * coeff k F := by
  rw [tl, mul_assoc, coeff_succ_X_mul, coeff_C_mul]

lemma coeff_lscale_zero (ℓ : A) (g : PowerSeries ℝ) :
    coeff 0 (lscale ℓ g) = MvPolynomial.C (coeff 0 g) := by
  rw [coeff_lscale, pow_zero, one_mul]

lemma coeff_lscale_one (ℓ : A) (g : PowerSeries ℝ) :
    coeff 1 (lscale ℓ g) = ℓ * MvPolynomial.C (coeff 1 g) := by
  rw [coeff_lscale, pow_one]

/-! ## Linear algebra in a unimodular basis -/

/-- If `det(a, b) = 1`, then `w = det(w, b) a + det(a, w) b`. -/
lemma decomp_unimodular {a b : ℝ × ℝ} (h : det a b = 1) (w : ℝ × ℝ) :
    w = det w b • a + det a w • b := by
  unfold det at *
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  · linear_combination (-w.1) * h
  · linear_combination (-w.2) * h

lemma linG_unimodular {a b : ℝ × ℝ} (h : det a b = 1) (w : ℝ × ℝ) :
    linG w = MvPolynomial.C (det w b) * linG a + MvPolynomial.C (det a w) * linG b := by
  conv_lhs => rw [decomp_unimodular h w]
  rw [linG_add, linG_smul, linG_smul]

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℚ n) (cm : ComplementMap)

/-! ## The box of a unimodular cone is one point -/

/-- The vertex `vᵢ` has a unimodular tangent cone. -/
def IsUnimodular (i : ZMod n) : Prop := P.Dz i = 1

/-- The unique lattice point of the primitive box: `⌈s₁⌉ a + ⌈s₂⌉ b`. -/
def boxPt (i : ZMod n) : Lat := ⌈P.sv (i - 1)⌉ • P.va i + ⌈P.sv i⌉ • P.vb i

variable {P}

/-- At a unimodular vertex the primitive box is the single point `boxPt`. -/
lemma boxL_unimodular {i : ZMod n} (hU : P.IsUnimodular i) : P.boxL i = {P.boxPt i} := by
  have hD : detZ (P.va i) (P.vb i) = 1 := hU
  have hD' : ((P.Dz i : ℤ) : ℚ) = 1 := by rw [show P.Dz i = 1 from hU]; simp
  ext x
  rw [P.mem_boxL, Finset.mem_singleton, Fa, Fb, hD']
  have hb : P.pu (i - 1) = -P.vb i := by rw [vb, neg_neg]
  rw [hb]
  -- the box conditions say that two integer determinants are the ceilings
  have key : ∀ (d : ℤ) (s : ℚ), (0 ≤ (d : ℚ) - s ∧ (d : ℚ) - s < 1) ↔ d = ⌈s⌉ := by
    intro d s
    rw [eq_comm, Int.ceil_eq_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [key, key]
  unfold boxPt
  generalize P.va i = a at hD ⊢
  generalize P.vb i = b at hD ⊢
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨x1, x2⟩ := x
  simp only [ detZ, Prod.fst_neg, Prod.snd_neg, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hD ⊢
  set c1 := ⌈P.sv (i - 1)⌉
  set c2 := ⌈P.sv i⌉
  constructor
  · rintro ⟨h2, h1⟩
    constructor
    · linear_combination (-x1) * hD + a1 * h1 + b1 * h2
    · linear_combination (-x2) * hD + a2 * h1 + b2 * h2
  · rintro ⟨rfl, rfl⟩
    constructor
    · linear_combination c2 * hD
    · linear_combination c1 * hD

/-- The box point, seen from the vertex: `boxPt - vᵢ = τᵢ₋₁ a + τᵢ b`. -/
lemma cR_boxPt {i : ZMod n} (hU : P.IsUnimodular i) :
    cR (P.boxPt i) = P.toReal.v i + (P.tau (i - 1) • P.aR i + P.tau i • P.bR i) := by
  have hD : detZ (P.va i) (P.vb i) = 1 := hU
  have h1 : P.sv i = det (toQ (P.va i)) (P.v i) := rfl
  have h2 : P.sv (i - 1) = det (toQ (-P.vb i)) (P.v i) := by rw [← P.sv_pred, vb, neg_neg]
  rw [toReal_v, aR, bR]
  simp only [tau, boxPt, cR, castR, toQ]
  generalize P.sv (i - 1) = s1 at h2 ⊢
  generalize P.sv i = s2 at h1 ⊢
  generalize P.va i = a at hD h1 h2 ⊢
  generalize P.vb i = b at hD h1 h2 ⊢
  generalize P.v i = v at h1 h2 ⊢
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨v1, v2⟩ := v
  simp only [detZ, toQ, det, Prod.fst_neg, Prod.snd_neg] at hD h1 h2
  push_cast at h2
  have hDq : (a1 : ℚ) * b2 - a2 * b1 = 1 := by exact_mod_cast hD
  have e1 : v1 = s1 * a1 + s2 * b1 := by
    rw [h1, h2]; linear_combination (-v1) * hDq
  have e2 : v2 = s1 * a2 + s2 * b2 := by
    rw [h1, h2]; linear_combination (-v2) * hDq
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · push_cast; rw [e1]; push_cast; ring
  · push_cast; rw [e2]; push_cast; ring

/-! ## Formula (25) -/

/-- **The Berline–Vergne formula for a unimodular vertex** (formula (25) of their paper, arXiv v3):
`μ_{vᵢ} = e^{τᵢ₋₁ y_a + τᵢ y_b}/((1 - e^{y_b})(1 - e^{y_a})) + μ_{eᵢ}/y_a + μ_{eᵢ₋₁}/y_b - 1/(y_a y_b)`,
with `y_c = t⟨ξ, c⟩`. -/
theorem muV_unimodular {i : ZMod n} (hU : P.IsUnimodular i) :
    algebraMap PS KK (P.muV cm i) =
      algebraMap PS KK (E (P.tau (i - 1) • P.aR i + P.tau i • P.bR i)) /
          algebraMap PS KK ((1 - E (P.bR i)) * (1 - E (P.aR i))) +
        algebraMap PS KK (P.muEG cm i) / algebraMap PS KK (tl (P.aR i)) +
        algebraMap PS KK (P.muEG cm (i - 1)) / algebraMap PS KK (tl (P.bR i)) -
        1 / (algebraMap PS KK (tl (P.aR i)) * algebraMap PS KK (tl (P.bR i))) := by
  have h := P.vertex_KK cm i
  have hC : (PowerSeries.C (MvPolynomial.C ((P.Dz i : ℤ) : ℝ) : A) : PS) = 1 := by
    rw [show P.Dz i = 1 from hU, Int.cast_one, map_one, map_one]
  rw [P.toFinset_indL, boxL_unimodular hU, sum_singleton, cR_boxPt hU, E_add, hC, one_mul] at h
  simp only [map_mul] at h
  have hE : algebraMap PS KK (E (P.toReal.v i)) ≠ 0 := by
    refine algebraMap_ne_zero' fun h0 => ?_
    have := E_mul_E_neg (P.toReal.v i)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  simp only [map_mul]
  apply bridge_field hE
  rw [one_mul]
  exact h

/-! ## The same formula without denominators -/

lemma unimod_field {F : Type*} [Field F] {x y ea eb f1 f2 m Ha Hb B1 B2 : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : 1 - ea ≠ 0) (hb : 1 - eb ≠ 0)
    (hm : m = f1 * f2 / ((1 - eb) * (1 - ea)) + Ha / x + Hb / y - 1 / (x * y))
    (hB1 : B1 = 1 / x + f1 / (1 - ea)) (hB2 : B2 = 1 / y + f2 / (1 - eb)) :
    x * y * m = x * y * (B1 * B2) + y * (Ha - B2) + x * (Hb - B1) := by
  rw [hm, hB1, hB2]
  field_simp
  ring

/-- `y_a y_b μ = y_a y_b B_{τ₁}(y_a) B_{τ₂}(y_b) + y_b (μ_{eᵢ} - B_{τ₂}(y_b)) + y_a (μ_{eᵢ₋₁} - B_{τ₁}(y_a))`:
formula (25) with `e^{τy}/(1 - e^y) = B_τ(y) - 1/y`. Since `μ_{eᵢ} = B_{τ₂}(h_a)` and `h_a ≡ y_b`
modulo `y_a`, the right side is visibly divisible by `y_a y_b`. -/
theorem muV_unimodular_PS {i : ZMod n} (hU : P.IsUnimodular i) :
    tl (P.aR i) * tl (P.bR i) * P.muV cm i =
      tl (P.aR i) * tl (P.bR i) *
          (lscale (linG (P.aR i)) (Bser (P.tau (i - 1))) *
            lscale (linG (P.bR i)) (Bser (P.tau i))) +
        tl (P.bR i) * (P.muEG cm i - lscale (linG (P.bR i)) (Bser (P.tau i))) +
        tl (P.aR i) * (P.muEG cm (i - 1) - lscale (linG (P.aR i)) (Bser (P.tau (i - 1)))) := by
  have ha := linG_ne_zero (P.aR_ne_zero i)
  have hb := linG_ne_zero (P.bR_ne_zero i)
  apply IsFractionRing.injective PS KK
  simp only [map_mul, map_add, map_sub]
  have hE : E (P.tau (i - 1) • P.aR i + P.tau i • P.bR i) =
      lscale (MvPolynomial.C (P.tau (i - 1)) * linG (P.aR i)) (exp ℝ) *
        lscale (MvPolynomial.C (P.tau i) * linG (P.bR i)) (exp ℝ) := by
    rw [E_add, E, E, linG_smul, linG_smul]
  have hm := muV_unimodular cm hU
  rw [hE, map_mul, map_mul] at hm
  have ha' : 1 - algebraMap PS KK (E (P.aR i)) ≠ 0 := by
    rw [← map_one (algebraMap PS KK), ← map_sub]
    exact algebraMap_ne_zero' (one_sub_lscale_exp_ne_zero ha)
  have hb' : 1 - algebraMap PS KK (E (P.bR i)) ≠ 0 := by
    rw [← map_one (algebraMap PS KK), ← map_sub]
    exact algebraMap_ne_zero' (one_sub_lscale_exp_ne_zero hb)
  have hB1 : algebraMap PS KK (lscale (linG (P.aR i)) (Bser (P.tau (i - 1)))) =
      1 / algebraMap PS KK (tl (P.aR i)) +
        algebraMap PS KK (lscale (MvPolynomial.C (P.tau (i - 1)) * linG (P.aR i)) (exp ℝ)) /
          (1 - algebraMap PS KK (E (P.aR i))) := by
    rw [Bser_KK _ ha, map_sub, map_one]; rfl
  have hB2 : algebraMap PS KK (lscale (linG (P.bR i)) (Bser (P.tau i))) =
      1 / algebraMap PS KK (tl (P.bR i)) +
        algebraMap PS KK (lscale (MvPolynomial.C (P.tau i) * linG (P.bR i)) (exp ℝ)) /
          (1 - algebraMap PS KK (E (P.bR i))) := by
    rw [Bser_KK _ hb, map_sub, map_one]; rfl
  rw [map_sub, map_sub, map_one] at hm
  exact unimod_field (algebraMap_ne_zero' (tl_ne_zero (P.aR_ne_zero i)))
    (algebraMap_ne_zero' (tl_ne_zero (P.bR_ne_zero i))) ha' hb' hm hB1 hB2

/-! ## Formula (26): the constant term -/

variable (P) in
/-- `κ_a`, defined by `h_a = ⟨ξ, b⟩ + κ_a ⟨ξ, a⟩` for the edge `eᵢ` with complement `w`. -/
def kappaA (i : ZMod n) : ℝ := det (P.wR cm i) (P.bR i) / det (P.aR i) (P.wR cm i)

variable (P) in
/-- `κ_b`, defined by `h_b = ⟨ξ, a⟩ + κ_b ⟨ξ, b⟩` for the edge `eᵢ₋₁` with complement `w'`. -/
def kappaB (i : ZMod n) : ℝ := det (P.aR i) (P.wR cm (i - 1)) / det (P.wR cm (i - 1)) (P.bR i)

lemma det_aR_bR_one {i : ZMod n} (hU : P.IsUnimodular i) : det (P.aR i) (P.bR i) = 1 := by
  rw [P.det_aR_bR, show P.Dz i = 1 from hU, Int.cast_one]

lemma hl_unimodular {a b w : ℝ × ℝ} (h : det a b = 1) (hw : det a w ≠ 0) :
    MvPolynomial.C (1 / det a w) * linG w = linG b + MvPolynomial.C (det w b / det a w) * linG a := by
  rw [linG_unimodular h w, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    show 1 / det a w * det a w = 1 by field_simp, map_one, one_mul,
    show 1 / det a w * det w b = det w b / det a w by ring, add_comm]

lemma hl_unimodular' {a b w : ℝ × ℝ} (h : det a b = 1) (hw : det w b ≠ 0) :
    MvPolynomial.C (1 / det w b) * linG w = linG a + MvPolynomial.C (det a w / det w b) * linG b := by
  rw [linG_unimodular h w, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    show 1 / det w b * det w b = 1 by field_simp, map_one, one_mul,
    show 1 / det w b * det a w = det a w / det w b by ring]

/-- The edge function at `eᵢ` is `B_{τᵢ}` evaluated at `h_a = ⟨ξ,b⟩ + κ_a ⟨ξ,a⟩`. -/
lemma muEG_unimodular {i : ZMod n} (hU : P.IsUnimodular i) :
    P.muEG cm i = lscale (linG (P.bR i) + MvPolynomial.C (P.kappaA cm i) * linG (P.aR i))
      (Bser (P.tau i)) := by
  have hw := P.det_uR_wR_ne cm i
  rw [P.uR_eq_aR] at hw
  rw [muEG, muE, P.uR_eq_aR, hl_unimodular (det_aR_bR_one hU) hw, kappaA]

/-- The edge function at `eᵢ₋₁` is `B_{τᵢ₋₁}` evaluated at `h_b = ⟨ξ,a⟩ + κ_b ⟨ξ,b⟩`. -/
lemma muEG_pred_unimodular {i : ZMod n} (hU : P.IsUnimodular i) :
    P.muEG cm (i - 1) = lscale (linG (P.aR i) + MvPolynomial.C (P.kappaB cm i) * linG (P.bR i))
      (Bser (P.tau (i - 1))) := by
  have hdet : det (-P.bR i) (P.wR cm (i - 1)) = det (P.wR cm (i - 1)) (P.bR i) := by
    unfold det; simp only [Prod.fst_neg, Prod.snd_neg]; ring
  have hw := P.det_uR_wR_ne cm (i - 1)
  rw [P.uR_pred_eq, hdet] at hw
  rw [muEG, muE, P.uR_pred_eq, hdet, hl_unimodular' (det_aR_bR_one hU) hw, kappaB]

lemma coeff_two_tl_mul_tl (m m' : ℝ × ℝ) (F : PS) :
    coeff 2 (tl m * tl m' * F) = linG m * linG m' * coeff 0 F := by
  rw [mul_assoc]
  exact (coeff_succ_tl_mul m _ 1).trans (by rw [coeff_succ_tl_mul m' F 0, mul_assoc])

lemma coeff_two_tl_mul (m : ℝ × ℝ) (F : PS) : coeff 2 (tl m * F) = linG m * coeff 1 F :=
  coeff_succ_tl_mul m F 1

lemma coeff_zero_mul' (F G : PS) : coeff 0 (F * G) = coeff 0 F * coeff 0 G := by
  simp [coeff_mul]

/-- **The constant term at a unimodular vertex** (formula (26) of Berline–Vergne, for any
complement map): `μ_{vᵢ}(0) = B_{τ₁}(0) B_{τ₂}(0) + κ_a B'_{τ₂}(0) + κ_b B'_{τ₁}(0)`, where
`B_τ(0)`, `B'_τ(0)` are the first two coefficients of `Bser τ`. -/
theorem coeff_muV_unimodular {i : ZMod n} (hU : P.IsUnimodular i) :
    coeff 0 (P.muV cm i) = MvPolynomial.C
      (coeff 0 (Bser (P.tau (i - 1))) * coeff 0 (Bser (P.tau i)) +
        P.kappaA cm i * coeff 1 (Bser (P.tau i)) +
        P.kappaB cm i * coeff 1 (Bser (P.tau (i - 1)))) := by
  have hPS := muV_unimodular_PS cm hU
  rw [muEG_unimodular cm hU, muEG_pred_unimodular cm hU] at hPS
  have h := congrArg (coeff 2) hPS
  simp only [map_add, map_sub, coeff_two_tl_mul_tl, coeff_two_tl_mul, coeff_zero_mul',
    coeff_lscale_zero, coeff_lscale_one] at h
  have hab : linG (P.aR i) * linG (P.bR i) ≠ 0 :=
    mul_ne_zero (linG_ne_zero (P.aR_ne_zero i)) (linG_ne_zero (P.bR_ne_zero i))
  apply mul_left_cancel₀ hab
  simp only [map_add, map_mul]
  linear_combination h

/-- Formula (26) with the Bernoulli numbers evaluated:
`μ_{vᵢ}(0) = (½ - τ₁)(½ - τ₂) - κ_a (τ₂² - τ₂ + 1/6)/2 - κ_b (τ₁² - τ₁ + 1/6)/2`. -/
theorem constCoeff_muV_unimodular {i : ZMod n} (hU : P.IsUnimodular i) :
    (coeff 0 (P.muV cm i)).coeff 0 =
      (1 / 2 - P.tau (i - 1)) * (1 / 2 - P.tau i) -
        P.kappaA cm i * (P.tau i ^ 2 - P.tau i + 1 / 6) / 2 -
        P.kappaB cm i * (P.tau (i - 1) ^ 2 - P.tau (i - 1) + 1 / 6) / 2 := by
  rw [coeff_muV_unimodular cm hU, MvPolynomial.coeff_C, if_pos rfl, coeff_zero_Bser,
    coeff_zero_Bser, coeff_one_Bser, coeff_one_Bser]
  ring

/-! ## The Berline–Vergne complement -/

end Polygon

/-- The bilinear form of a scalar product. -/
def ScalarProduct.form (Q : ScalarProduct) (x y : ℚ × ℚ) : ℚ :=
  Q.q₁₁ * x.1 * y.1 + Q.q₁₂ * (x.1 * y.2 + x.2 * y.1) + Q.q₂₂ * x.2 * y.2

namespace Polygon

variable {n : ℕ} [NeZero n] {P : Polygon ℚ n}

/-- For the `Q`-orthogonal complement, `κ_a = -Q(a,b)/Q(a,a)`. -/
lemma kappaA_ofScalarProduct (Q : ScalarProduct) (i : ZMod n) :
    P.kappaA (ComplementMap.ofScalarProduct Q) i =
      ((-(Q.form (toQ (P.va i)) (toQ (P.vb i)) / Q.form (toQ (P.va i)) (toQ (P.va i))) : ℚ) : ℝ) := by
  unfold kappaA wR aR bR
  rw [det_castR, det_castR, ← Rat.cast_div]
  congr 1
  have hq := Q.pos_def (P.e i) (P.e_ne_zero i)
  have hr := (P.rq_pos i).ne'
  rw [show toQ (P.va i) = P.rq i • P.e i from P.toQ_pu_eq i]
  generalize P.e i = e at *
  generalize toQ (P.vb i) = b
  generalize P.rq i = r at *
  obtain ⟨e1, e2⟩ := e
  obtain ⟨b1, b2⟩ := b
  simp only [ComplementMap.ofScalarProduct, det, ScalarProduct.form, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at *
  have h1 : r * e1 * (Q.q₁₁ * e1 + Q.q₁₂ * e2) - r * e2 * -(Q.q₁₂ * e1 + Q.q₂₂ * e2) =
      r * (Q.q₁₁ * e1 ^ 2 + 2 * Q.q₁₂ * e1 * e2 + Q.q₂₂ * e2 ^ 2) := by ring
  have h2 : Q.q₁₁ * (r * e1) * (r * e1) + Q.q₁₂ * (r * e1 * (r * e2) + r * e2 * (r * e1)) +
      Q.q₂₂ * (r * e2) * (r * e2) = r ^ 2 * (Q.q₁₁ * e1 ^ 2 + 2 * Q.q₁₂ * e1 * e2 + Q.q₂₂ * e2 ^ 2) := by
    ring
  have hX := hq.ne'
  rw [h1, h2]
  field_simp
  ring

/-- For the `Q`-orthogonal complement, `κ_b = -Q(a,b)/Q(b,b)`. -/
lemma kappaB_ofScalarProduct (Q : ScalarProduct) (i : ZMod n) :
    P.kappaB (ComplementMap.ofScalarProduct Q) i =
      ((-(Q.form (toQ (P.va i)) (toQ (P.vb i)) / Q.form (toQ (P.vb i)) (toQ (P.vb i))) : ℚ) : ℝ) := by
  unfold kappaB wR aR bR
  rw [det_castR, det_castR, ← Rat.cast_div]
  congr 1
  have hq := Q.pos_def (P.e (i - 1)) (P.e_ne_zero _)
  have hr := (P.rq_pos (i - 1)).ne'
  rw [show toQ (P.vb i) = -(P.rq (i - 1) • P.e (i - 1)) by rw [vb, toQ_neg, P.toQ_pu_eq]]
  generalize P.e (i - 1) = e at *
  generalize toQ (P.va i) = a
  generalize P.rq (i - 1) = r at *
  obtain ⟨e1, e2⟩ := e
  obtain ⟨a1, a2⟩ := a
  simp only [ComplementMap.ofScalarProduct, det, ScalarProduct.form, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg] at *
  have h1 : -(Q.q₁₂ * e1 + Q.q₂₂ * e2) * -(r * e2) - (Q.q₁₁ * e1 + Q.q₁₂ * e2) * -(r * e1) =
      r * (Q.q₁₁ * e1 ^ 2 + 2 * Q.q₁₂ * e1 * e2 + Q.q₂₂ * e2 ^ 2) := by ring
  have h2 : Q.q₁₁ * -(r * e1) * -(r * e1) + Q.q₁₂ * (-(r * e1) * -(r * e2) + -(r * e2) * -(r * e1)) +
      Q.q₂₂ * -(r * e2) * -(r * e2) =
      r ^ 2 * (Q.q₁₁ * e1 ^ 2 + 2 * Q.q₁₂ * e1 * e2 + Q.q₂₂ * e2 ^ 2) := by
    ring
  have hX := hq.ne'
  rw [h1, h2]
  field_simp
  ring

/-- **Formula (26) of Berline–Vergne**: for the `Q`-orthogonal complement and a unimodular vertex
`vᵢ = s₁ a + s₂ b`, with `τ₁ = ⌈s₁⌉ - s₁`, `τ₂ = ⌈s₂⌉ - s₂`,
`μ(0) = (½ - τ₁)(½ - τ₂) + Q(a,b)/Q(a,a) (1/12 - τ₂/2 + τ₂²/2) + Q(a,b)/Q(b,b) (1/12 - τ₁/2 + τ₁²/2)`. -/
theorem constCoeff_muV_ofScalarProduct (Q : ScalarProduct) {i : ZMod n}
    (hU : P.IsUnimodular i) :
    (coeff 0 (P.muV (ComplementMap.ofScalarProduct Q) i)).coeff 0 =
      (1 / 2 - P.tau (i - 1)) * (1 / 2 - P.tau i) +
        (Q.form (toQ (P.va i)) (toQ (P.vb i)) / Q.form (toQ (P.va i)) (toQ (P.va i)) : ℚ) *
          (1 / 12 - P.tau i / 2 + P.tau i ^ 2 / 2) +
        (Q.form (toQ (P.va i)) (toQ (P.vb i)) / Q.form (toQ (P.vb i)) (toQ (P.vb i)) : ℚ) *
          (1 / 12 - P.tau (i - 1) / 2 + P.tau (i - 1) ^ 2 / 2) := by
  rw [constCoeff_muV_unimodular _ hU, kappaA_ofScalarProduct, kappaB_ofScalarProduct]
  push_cast
  ring

/-- At a unimodular *lattice* vertex (`τ₁ = τ₂ = 0`):
`μ(0) = 1/4 + (Q(a,b)/Q(a,a) + Q(a,b)/Q(b,b))/12`. -/
theorem constCoeff_muV_lattice (Q : ScalarProduct) (hP : P.IsLattice) {i : ZMod n}
    (hU : P.IsUnimodular i) :
    (coeff 0 (P.muV (ComplementMap.ofScalarProduct Q) i)).coeff 0 =
      1 / 4 + ((Q.form (toQ (P.va i)) (toQ (P.vb i)) / Q.form (toQ (P.va i)) (toQ (P.va i)) : ℚ) +
        (Q.form (toQ (P.va i)) (toQ (P.vb i)) / Q.form (toQ (P.vb i)) (toQ (P.vb i)) : ℚ)) / 12 := by
  rw [constCoeff_muV_ofScalarProduct Q hU, P.tau_eq_zero hP, P.tau_eq_zero hP]
  ring

end Polygon

end Brion2D
