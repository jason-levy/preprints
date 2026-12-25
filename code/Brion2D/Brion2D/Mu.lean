import Brion2D.Formal
import Brion2D.Brion
import Brion2D.Complement
import Brion2D.RealPolygon

/-!
# The functions `μ` of edges and vertices, and their analyticity

Let `P` be a rational polygon and `cm` a complement map. Write `uᵢ` for the primitive integer
vector along the edge `eᵢ`, `wᵢ = cm.c eᵢ` for its chosen complement, `sᵢ = det(uᵢ, vᵢ)` and
`τᵢ = ⌈sᵢ⌉ - sᵢ ∈ [0,1)`.

* The transverse cone of the edge `i` is the half-line `sᵢ + ℝ₊` in `ℝ²/ℝuᵢ ≅ ℝ` (coordinate
  `det(uᵢ, ·)`, lattice `ℤ`). Its `μ` is `B_{τᵢ}(y) = e^{τᵢ y}/(1 - e^y) + 1/y`, pulled back to
  `ℝ²*` through the complement: `y = ⟨ξ, wᵢ⟩ / det(uᵢ, wᵢ)`. This is `muE`.
* At the vertex `vᵢ`, with `a = uᵢ`, `b = -u_{i-1}` and `D = det(a, b)`, the defining relation
  `S(Cᵢ) = e^{⟨ξ,vᵢ⟩} μ_{vᵢ} + μ_{eᵢ} I(vᵢ + ℝ₊a) + μ_{e_{i-1}} I(vᵢ + ℝ₊b) + I(Cᵢ)` says
  `t² ⟨ξ,a⟩ ⟨ξ,b⟩ μ_{vᵢ} = Ψᵢ`, where (with `Td(y) = y/(e^y - 1)`)
  `Ψᵢ = (∑_{x ∈ Πᵢ ∩ ℤ²} e^{t⟨ξ, x - vᵢ⟩}) Td(t⟨ξ,a⟩) Td(t⟨ξ,b⟩) - D
        + t⟨ξ,b⟩ μ_{eᵢ} + t⟨ξ,a⟩ μ_{e_{i-1}}`  (`Psi`).

The main theorem `Polygon.mu_vertex_analytic` (the 2D case of Berline–Vergne, Prop. 4.9, for an
arbitrary complement map) says that `Ψᵢ` is divisible by `t² ⟨ξ,a⟩⟨ξ,b⟩` with a graded quotient,
i.e. `μ_{vᵢ}` is a genuine power series in `ξ`. The proof is the residue argument: in the
coordinates `(⟨ξ,a⟩, ⟨ξ,b⟩)` we restrict to each coordinate axis, where everything reduces to the
one-dimensional identity `residue_1d`, using that the lattice points of the fundamental
parallelogram project bijectively onto `D` consecutive integers.
-/

open PowerSeries Finset

noncomputable section

namespace Brion2D

/-! ## Frames -/

/-- The global coordinates: `m ↦ ⟨ξ, m⟩ = m₁ ξ₀ + m₂ ξ₁`. -/
def linG (m : ℝ × ℝ) : A := MvPolynomial.C m.1 * MvPolynomial.X 0 + MvPolynomial.C m.2 * MvPolynomial.X 1

lemma isHomogeneous_lin (c₀ c₁ : ℝ) :
    (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 : A).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)

lemma eval_lin_axis1 (c₀ c₁ d : ℝ) :
    MvPolynomial.eval ![0, d] (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 : A) =
      c₁ * d := by simp

lemma eval_lin_axis0 (c₀ c₁ d : ℝ) :
    MvPolynomial.eval ![d, 0] (MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 : A) =
      c₀ * d := by simp

lemma Graded.sum {ι : Type*} (s : Finset ι) (F : ι → PS) (h : ∀ i ∈ s, Graded (F i)) :
    Graded (∑ i ∈ s, F i) := fun k => by
  rw [map_sum]; exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => h i hi k

lemma map_lscale (φ : A →ₐ[ℝ] A) (ℓ : A) (g : PowerSeries ℝ) :
    PowerSeries.map (φ : A →+* A) (lscale ℓ g) = lscale (φ ℓ) g := by
  ext k
  simp [lscale, coeff_rescale, coeff_map]

lemma graded_map_aeval {g : Fin 2 → A} (hg : ∀ i, (g i).IsHomogeneous 1) {F : PS}
    (hF : Graded F) : Graded (PowerSeries.map (MvPolynomial.aeval g : A →ₐ[ℝ] A).toRingHom F) :=
  fun k => by
    rw [coeff_map]
    simpa using (hF k).aeval g hg

lemma rescale_zero_Td : rescale (0 : ℝ) Td = 1 := by
  rw [rescale_zero]
  simp [Td, bernoulliPowerSeries]

/-! ## Vertex data of a rational polygon -/

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℚ n) (cm : ComplementMap)

/-- `τᵢ = ⌈sᵢ⌉ - sᵢ`. -/
def tau (i : ZMod n) : ℝ := ((⌈P.sv i⌉ : ℚ) - P.sv i : ℚ)

/-! ### Real data -/

/-- `a`, `b`, `uᵢ` and the complement `wᵢ` as real vectors. -/
def aR (i : ZMod n) : ℝ × ℝ := castR (toQ (P.va i))
def bR (i : ZMod n) : ℝ × ℝ := castR (toQ (P.vb i))
def uR (j : ZMod n) : ℝ × ℝ := castR (toQ (P.pu j))
def wR (j : ZMod n) : ℝ × ℝ := castR (cm.c (P.e j))

lemma det_aR_bR (i : ZMod n) : det (P.aR i) (P.bR i) = (P.Dz i : ℝ) := by
  rw [aR, bR, det_castR, det_toQ]; rfl

lemma det_uR_wR_ne (j : ZMod n) : det (P.uR j) (P.wR cm j) ≠ 0 := by
  obtain ⟨r, hr, hr'⟩ := P.toQ_pu j
  rw [uR, wR, det_castR, hr']
  have := cm.transverse (P.e j) (P.e_ne_zero j)
  have h2 : det (r • P.e j) (cm.c (P.e j)) = r * det (P.e j) (cm.c (P.e j)) := by
    det_simp; ring
  rw [h2]
  exact_mod_cast mul_ne_zero hr.ne' this

/-- The local coordinates at `vᵢ`: `m = c₀ a + c₁ b ↦ c₀ ξ₀ + c₁ ξ₁`. -/
def linL (i : ZMod n) (m : ℝ × ℝ) : A :=
  MvPolynomial.C (det m (P.bR i) / P.Dz i) * MvPolynomial.X 0 +
    MvPolynomial.C (det (P.aR i) m / P.Dz i) * MvPolynomial.X 1

/-- The change of coordinates from local to global. -/
def iota (i : ZMod n) : A →ₐ[ℝ] A := MvPolynomial.aeval ![linG (P.aR i), linG (P.bR i)]

lemma iota_linL (i : ZMod n) (m : ℝ × ℝ) : P.iota i (P.linL i m) = linG m := by
  have hD : (P.Dz i : ℝ) ≠ 0 := by exact_mod_cast (P.Dz_pos i).ne'
  have hDD := P.det_aR_bR i
  simp only [linL, iota, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, linG, MvPolynomial.algebraMap_eq]
  have e1 : (det m (P.bR i) / P.Dz i) * (P.aR i).1 + (det (P.aR i) m / P.Dz i) * (P.bR i).1
      = m.1 := by
    rw [← hDD] at hD ⊢; field_simp; unfold det; ring
  have e2 : (det m (P.bR i) / P.Dz i) * (P.aR i).2 + (det (P.aR i) m / P.Dz i) * (P.bR i).2
      = m.2 := by
    rw [← hDD] at hD ⊢; field_simp; unfold det; ring
  rw [← e1, ← e2]
  simp only [map_add, map_mul]
  ring

/-! ### The edge functions `μ_e` and the series `Ψ` -/

/-- `μ_{e_j}(ξ) = B_{τⱼ}(⟨ξ, wⱼ⟩ / det(uⱼ, wⱼ))`, in the frame `f`. -/
def muE (f : ℝ × ℝ → A) (j : ZMod n) : PS :=
  lscale (MvPolynomial.C (1 / det (P.uR j) (P.wR cm j)) * f (P.wR cm j)) (Bser (P.tau j))

/-- `Ψᵢ = t² ⟨ξ,a⟩⟨ξ,b⟩ μ_{vᵢ}`, written in the frame `f`. -/
def Psi (f : ℝ × ℝ → A) (i : ZMod n) : PS :=
  (∑ x ∈ P.boxL i, lscale (f (castR (toQ x) - castR (P.v i))) (exp ℝ)) *
      lscale (f (P.aR i)) Td * lscale (f (P.bR i)) Td -
    PowerSeries.C (MvPolynomial.C (P.Dz i : ℝ)) +
    X * PowerSeries.C (f (P.bR i)) * P.muE cm f i +
    X * PowerSeries.C (f (P.aR i)) * P.muE cm f (i - 1)

lemma map_Psi (i : ZMod n) (φ : A →ₐ[ℝ] A) (f f' : ℝ × ℝ → A) (h : ∀ m, φ (f m) = f' m) :
    PowerSeries.map (φ : A →+* A) (P.Psi cm f i) = P.Psi cm f' i := by
  simp only [Psi, muE, map_add, map_sub, map_mul, map_sum, map_lscale, h, PowerSeries.map_C,
    PowerSeries.map_X, AlgHom.coe_toRingHom, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]

/-! ### Analyticity of `μ_v` -/

lemma graded_Psi_linL (i : ZMod n) : Graded (P.Psi cm (P.linL i) i) := by
  have hl : ∀ m, (P.linL i m).IsHomogeneous 1 := fun m => isHomogeneous_lin _ _
  have hmu : ∀ j, Graded (P.muE cm (P.linL i) j) := fun j => by
    apply graded_lscale
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul (hl (P.wR cm j))
  unfold Psi
  refine ((((Graded.sum _ _ fun x _ => graded_lscale (hl _) _).mul
    (graded_lscale (hl _) _)).mul (graded_lscale (hl _) _)).sub (graded_C _)).add
    (graded_X_mul (hl _) (hmu _)) |>.add (graded_X_mul (hl _) (hmu _))

lemma castR_det_sub (p q r : ℚ × ℚ) :
    det (castR p) (castR q - castR r) = ((det p (q - r) : ℚ) : ℝ) := by
  rw [← castR_sub, det_castR]

lemma uR_eq_aR (i : ZMod n) : P.uR i = P.aR i := rfl

lemma uR_pred_eq (i : ZMod n) : P.uR (i - 1) = -P.bR i := by
  simp [uR, bR, vb, toQ_neg, castR]

lemma detZ_pu_pred_va (i : ZMod n) : detZ (P.pu (i - 1)) (P.va i) = P.Dz i := by
  simp only [Dz, vb, detZ, Prod.fst_neg, Prod.snd_neg]; ring

lemma detZ_va_vb (i : ZMod n) : detZ (P.va i) (P.vb i) = P.Dz i := rfl

lemma sum_box_tau (τ s : ℚ) (hτ : τ = ⌈s⌉ - s) (D : ℕ) :
    ∑ j ∈ range D, rescale (((⌈s⌉ + j - s : ℚ)) : ℝ) (exp ℝ) =
      ∑ j ∈ range D, rescale ((τ : ℝ) + j) (exp ℝ) := by
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [hτ]; push_cast; ring

/-- The residue of `Ψᵢ` along `⟨ξ, a⟩ = 0` vanishes. -/
lemma ev_axis1 (i : ZMod n) : ev ![0, (P.Dz i : ℝ)] (P.Psi cm (P.linL i) i) = 0 := by
  have hD : (P.Dz i : ℝ) ≠ 0 := by exact_mod_cast (P.Dz_pos i).ne'
  have hf : ∀ m, MvPolynomial.eval ![0, (P.Dz i : ℝ)] (P.linL i m) = det (P.aR i) m := by
    intro m; rw [linL, eval_lin_axis1]; field_simp
  have hw := P.det_uR_wR_ne cm i
  -- the box sum
  have hbox : ∑ x ∈ P.boxL i, rescale (det (P.aR i) (castR (toQ x) - castR (P.v i))) (exp ℝ) =
      ∑ j ∈ range (P.Dn i), rescale (P.tau i + j) (exp ℝ) := by
    have e1 : ∀ x ∈ P.boxL i, rescale (det (P.aR i) (castR (toQ x) - castR (P.v i))) (exp ℝ) =
        rescale (((detZ (P.va i) x : ℚ) - P.sv i : ℚ) : ℝ) (exp ℝ) := by
      intro x _
      rw [aR, castR_det_sub, ← P.Fa_eq]; rfl
    rw [sum_congr rfl e1]
    rw [box_sum (q := P.va i) (r := P.va i) (P.pu_gcd i) (detZ_self _)
      (fun y hy => detZ_ker (P.pu_gcd i) hy) (P.sv i) (P.Dn i) (P.Dn_pos i) (P.Fb i) ?hH
      (P.boxL i) ?hBx (fun y : ℚ => rescale (y : ℝ) (exp ℝ))]
    · exact sum_box_tau _ _ rfl _
    case hH =>
      intro x k
      simp only [Fb, detZ_add_right, detZ_smul_right]
      rw [show detZ (P.pu (i - 1)) (P.va i) = P.Dz i from P.detZ_pu_pred_va i, ← P.Dn_cast]
      push_cast; ring
    case hBx =>
      intro x
      rw [mem_boxL, ← P.Dn_cast]
      push_cast
      rfl
  have hres := residue_1d (P.tau i) (P.Dn i) (P.Dn_pos i)
  have hDn : ((P.Dn i : ℕ) : ℝ) = (P.Dz i : ℝ) := by exact_mod_cast P.Dn_cast i
  simp only [Psi, muE, map_add, map_sub, map_mul, map_sum, ev_lscale, ev_C, ev_X, hf,
    MvPolynomial.eval_C, det_self, rescale_zero_Td, mul_one, P.det_aR_bR, uR_eq_aR]
  rw [hbox, one_div, inv_mul_cancel₀ (by rw [← uR_eq_aR]; exact hw), rescale_one,
    RingHom.id_apply, ← hDn, hres]
  simp only [map_zero, mul_zero, add_zero, zero_mul]
  ring

/-- The residue of `Ψᵢ` along `⟨ξ, b⟩ = 0` vanishes. -/
lemma ev_axis0 (i : ZMod n) : ev ![(P.Dz i : ℝ), 0] (P.Psi cm (P.linL i) i) = 0 := by
  have hD : (P.Dz i : ℝ) ≠ 0 := by exact_mod_cast (P.Dz_pos i).ne'
  have hf : ∀ m, MvPolynomial.eval ![(P.Dz i : ℝ), 0] (P.linL i m) = det m (P.bR i) := by
    intro m; rw [linL, eval_lin_axis0]; field_simp
  have hw := P.det_uR_wR_ne cm (i - 1)
  have hbox : ∑ x ∈ P.boxL i, rescale (det (castR (toQ x) - castR (P.v i)) (P.bR i)) (exp ℝ) =
      ∑ j ∈ range (P.Dn i), rescale (P.tau (i - 1) + j) (exp ℝ) := by
    have e1 : ∀ x ∈ P.boxL i, rescale (det (castR (toQ x) - castR (P.v i)) (P.bR i)) (exp ℝ) =
        rescale (((detZ (P.pu (i - 1)) x : ℚ) - P.sv (i - 1) : ℚ) : ℝ) (exp ℝ) := by
      intro x _
      have : det (castR (toQ x) - castR (P.v i)) (P.bR i) =
          det (P.uR (i - 1)) (castR (toQ x) - castR (P.v i)) := by
        rw [P.uR_pred_eq, det_swap]; det_simp; ring
      rw [this, uR, castR_det_sub, ← P.Fb_eq]; rfl
    rw [sum_congr rfl e1]
    rw [box_sum (q := P.pu (i - 1)) (r := P.vb i) (P.pu_gcd (i - 1))
      (by simp only [vb]; rw [show -P.pu (i - 1) = (-1 : ℤ) • P.pu (i - 1) by simp,
        detZ_smul_right, detZ_self, mul_zero])
      (fun y hy => by
        obtain ⟨k, hk⟩ := detZ_ker (P.pu_gcd (i - 1)) hy
        exact ⟨-k, by rw [hk, vb, smul_neg, neg_smul, neg_neg]⟩)
      (P.sv (i - 1)) (P.Dn i) (P.Dn_pos i) (P.Fa i) ?hH (P.boxL i) ?hBx
      (fun y : ℚ => rescale (y : ℝ) (exp ℝ))]
    · exact sum_box_tau _ _ rfl _
    case hH =>
      intro x k
      simp only [Fa, detZ_add_right, detZ_smul_right, P.detZ_va_vb]
      rw [← P.Dn_cast]; push_cast; ring
    case hBx =>
      intro x
      rw [mem_boxL, ← P.Dn_cast, and_comm]
      push_cast
      rfl
  have hres := residue_1d (P.tau (i - 1)) (P.Dn i) (P.Dn_pos i)
  have hDn : ((P.Dn i : ℕ) : ℝ) = (P.Dz i : ℝ) := by exact_mod_cast P.Dn_cast i
  have hratio : det (P.wR cm (i - 1)) (P.bR i) = det (P.uR (i - 1)) (P.wR cm (i - 1)) := by
    rw [P.uR_pred_eq]; det_simp; ring
  simp only [Psi, muE, map_add, map_sub, map_mul, map_sum, ev_lscale, ev_C, ev_X, hf,
    MvPolynomial.eval_C, det_self, rescale_zero_Td, mul_one, P.det_aR_bR]
  rw [hbox, hratio, one_div_mul_cancel hw, rescale_one, RingHom.id_apply, ← hDn, hres]
  simp only [map_zero, mul_zero, add_zero, zero_mul]
  ring

/-- **Analyticity of the vertex function** (Berline–Vergne, Prop. 4.9, in dimension 2, for an
arbitrary complement map): `Ψᵢ = t² ⟨ξ,a⟩ ⟨ξ,b⟩ μ_{vᵢ}` for a graded power series `μ_{vᵢ}`. -/
theorem mu_vertex_analytic (i : ZMod n) :
    ∃ μ : PS, Graded μ ∧
      P.Psi cm linG i = X ^ 2 * PowerSeries.C (linG (P.aR i) * linG (P.bR i)) * μ := by
  have hD : (P.Dz i : ℝ) ≠ 0 := by exact_mod_cast (P.Dz_pos i).ne'
  obtain ⟨Q, hQ, hΨ⟩ := exists_graded_quotient (P.graded_Psi_linL cm i) hD hD
    (P.ev_axis0 cm i) (P.ev_axis1 cm i)
  refine ⟨PowerSeries.map (P.iota i).toRingHom Q, graded_map_aeval ?_ hQ, ?_⟩
  · intro j; fin_cases j <;> exact isHomogeneous_lin _ _
  · rw [← P.map_Psi cm i (P.iota i) _ _ (P.iota_linL i), hΨ]
    simp only [map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C]
    congr 2
    have h0 : (P.iota i) (MvPolynomial.X 0) = linG (P.aR i) := by simp [iota]
    have h1 : (P.iota i) (MvPolynomial.X 1) = linG (P.bR i) := by simp [iota]
    have h0' : ((P.iota i).toRingHom : A →+* A) (MvPolynomial.X 0) = linG (P.aR i) := h0
    have h1' : ((P.iota i).toRingHom : A →+* A) (MvPolynomial.X 1) = linG (P.bR i) := h1
    rw [map_mul] at *; exact congrArg₂ _ (congrArg _ h0) (congrArg _ h1)

end Polygon

end Brion2D
