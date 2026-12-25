import Brion2D.Polygon
import Brion2D.DiffVal
import Brion2D.ImportsAnalysis

/-!
# Real polygons

Geometry of a convex polygon `P ⊆ ℝ²` used by the formal integral Brion theorem
(`FormalInt.lean`): the pairing `⟨ξ, x⟩`, half-open parallelograms `c + [0,1) u + [0,1) w` and
their Cramer coordinates, real indicator functions, and for each tangent cone `Cᵢ` the identity
`Δ_{-e_{i-1}} Δ_{eᵢ} [Cᵢ] = [vᵢ + [0,1) eᵢ + [0,1)(-e_{i-1})]` (`Polygon.diffs_indR_cone`). Also
the Brianchon–Gram identity for real indicators and the inclusion of rational polygons into `ℝ²`.
-/

open MeasureTheory Set Real Finset

noncomputable section

namespace Brion2D

/-! ## The pairing `⟨ξ, x⟩` -/

/-- The standard pairing `⟨ξ, x⟩ = ξ₁ x₁ + ξ₂ x₂` on `ℝ²`. -/
def dot (ξ x : ℝ × ℝ) : ℝ := ξ.1 * x.1 + ξ.2 * x.2

lemma dot_add (ξ x y : ℝ × ℝ) : dot ξ (x + y) = dot ξ x + dot ξ y := by
  simp only [dot, Prod.fst_add, Prod.snd_add]; ring

lemma dot_sub (ξ x y : ℝ × ℝ) : dot ξ (x - y) = dot ξ x - dot ξ y := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring

lemma dot_neg (ξ x : ℝ × ℝ) : dot ξ (-x) = -dot ξ x := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

lemma dot_smul (ξ x : ℝ × ℝ) (t : ℝ) : dot ξ (t • x) = t * dot ξ x := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma continuous_dot (ξ : ℝ × ℝ) : Continuous (dot ξ) := by
  unfold dot; fun_prop

/-! ## Translation invariance of Lebesgue measure -/

instance : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ## Parallelograms -/

/-- The linear map `(s, t) ↦ s • u + t • w`. -/
def linPair (u w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![u.1, w.1; u.2, w.2])

lemma linPair_apply (u w p : ℝ × ℝ) : linPair u w p = p.1 • u + p.2 • w := by
  simp only [linPair, LinearMap.coe_toContinuousLinearMap', Matrix.toLin_finTwoProd_apply]
  refine Prod.ext ?_ ?_ <;> simp <;> ring

lemma det_linPair (u w : ℝ × ℝ) : (linPair u w).det = det u w := by
  rw [ContinuousLinearMap.det, linPair, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  unfold det; ring

/-- The half-open parallelogram `c + [0,1) u + [0,1) w`. -/
def para (c u w : ℝ × ℝ) : Set (ℝ × ℝ) := (fun p => c + linPair u w p) '' (Set.Ico 0 1 ×ˢ Set.Ico 0 1)

/-! ## The half-open box in Cramer coordinates -/

/-- If `det(a, b) = D ≠ 0`, every `y` is `c + (det(y-c, b)/D) a + (det(a, y-c)/D) b`. -/
lemma cramer_decomp (a b c y : ℝ × ℝ) (hD : det a b ≠ 0) :
    y = c + linPair a b (det (y - c) b / det a b, det a (y - c) / det a b) := by
  rw [linPair_apply]
  have h1 : det (y - c) b * a.1 + det a (y - c) * b.1 = det a b * (y.1 - c.1) := by
    unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  have h2 : det (y - c) b * a.2 + det a (y - c) * b.2 = det a b * (y.2 - c.2) := by
    unfold det; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    calc y.1 = c.1 + det a b * (y.1 - c.1) / det a b := by rw [mul_div_cancel_left₀ _ hD]; ring
      _ = _ := by rw [← h1]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    calc y.2 = c.2 + det a b * (y.2 - c.2) / det a b := by rw [mul_div_cancel_left₀ _ hD]; ring
      _ = _ := by rw [← h2]; ring

lemma det_linPair_left (a b c : ℝ × ℝ) (p : ℝ × ℝ) :
    det (c + linPair a b p - c) b = p.1 * det a b := by
  rw [linPair_apply]; unfold det
  simp only [add_sub_cancel_left, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

lemma det_linPair_right (a b c : ℝ × ℝ) (p : ℝ × ℝ) :
    det a (c + linPair a b p - c) = p.2 * det a b := by
  rw [linPair_apply]; unfold det
  simp only [add_sub_cancel_left, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- Membership in a parallelogram via the two Cramer coordinates. -/
lemma mem_para_iff (a b c y : ℝ × ℝ) (hD : 0 < det a b) :
    y ∈ para c a b ↔ (0 ≤ det (y - c) b ∧ det (y - c) b < det a b) ∧
      (0 ≤ det a (y - c) ∧ det a (y - c) < det a b) := by
  constructor
  · rintro ⟨p, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [det_linPair_left, det_linPair_right]
    exact ⟨⟨by positivity, by nlinarith⟩, ⟨by positivity, by nlinarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, (cramer_decomp a b c y hD.ne').symm⟩
    · exact div_nonneg h1 hD.le
    · exact (div_lt_one hD).mpr h2
    · exact div_nonneg h3 hD.le
    · exact (div_lt_one hD).mpr h4

lemma para_subset_closed (a b c : ℝ × ℝ) :
    para c a b ⊆ (fun p => c + linPair a b p) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  image_mono (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

lemma isCompact_closed_para (a b c : ℝ × ℝ) (r : ℝ) :
    IsCompact ((fun p => c + linPair a b p) '' (Set.Icc 0 r ×ˢ Set.Icc 0 r)) :=
  (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

/-! ## Real indicator functions -/

/-- The real-valued indicator of a subset of `ℝ²`. -/
def indR (s : Set (ℝ × ℝ)) : ℝ × ℝ → ℝ := fun x => (chi s x : ℝ)

lemma indR_eq_ite {s : Set (ℝ × ℝ)} {x : ℝ × ℝ} {p : Prop} [Decidable p] (h : x ∈ s ↔ p) :
    indR s x = if p then 1 else 0 := by
  rw [indR, chi_eq_ite h]; split_ifs <;> simp

/-! ## Real polygons: tangent cones and their parallelograms -/

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℝ n)

lemma continuous_L (i : ZMod n) : Continuous (P.L i) := by
  unfold L det; fun_prop

lemma diff_indR_halfPlane (i : ZMod n) : diff (P.e i) (indR (P.halfPlane i)) = 0 := by
  funext x
  have h : x - P.e i ∈ P.halfPlane i ↔ x ∈ P.halfPlane i := by
    simp only [halfPlane, Set.mem_setOf_eq, L, det_sub_right, det_self,
      sub_zero]
  simp only [diff, indR, Pi.zero_apply]
  by_cases hx : x ∈ P.halfPlane i
  · rw [chi_of_mem hx, chi_of_mem (h.mpr hx), sub_self]
  · rw [chi_of_not_mem hx, chi_of_not_mem (fun h' => hx (h.mp h')), sub_self]

/-- The determinant `D = det(e_{i-1}, eᵢ) > 0` at the vertex `vᵢ`. -/
def D (i : ZMod n) : ℝ := det (P.e (i - 1)) (P.e i)

lemma det_e_neg (i : ZMod n) : det (P.e i) (-P.e (i - 1)) = P.D i := by
  rw [det_neg_right, det_swap, neg_neg]; rfl

/-- The fundamental parallelogram `vᵢ + [0,1)(-e_{i-1}) + [0,1) eᵢ` of the tangent cone,
in terms of the edge functionals. -/
def rbox (i : ZMod n) : Set (ℝ × ℝ) :=
  {y | (0 ≤ P.L (i - 1) y ∧ P.L (i - 1) y < P.D i) ∧ (0 ≤ P.L i y ∧ P.L i y < P.D i)}

lemma rbox_eq_para (i : ZMod n) : P.rbox i = para (P.v i) (P.e i) (-P.e (i - 1)) := by
  have hDD := P.det_e_neg i
  have hD : 0 < det (P.e i) (-P.e (i - 1)) := by rw [hDD]; exact P.det_e_pos i
  ext y
  rw [mem_para_iff _ _ _ _ hD, hDD]
  have h1 : det (y - P.v i) (-P.e (i - 1)) = P.L (i - 1) y := by
    rw [P.L_pred, det_neg_right, det_swap, neg_neg]
  have h2 : det (P.e i) (y - P.v i) = P.L i y := rfl
  rw [h1, h2]
  rfl

lemma measurableSet_rbox (i : ZMod n) : MeasurableSet (P.rbox i) := by
  have hc1 := P.continuous_L (i - 1)
  have hc2 := P.continuous_L i
  exact ((measurableSet_le continuous_const.measurable hc1.measurable).inter
    (measurableSet_lt hc1.measurable continuous_const.measurable)).inter
    ((measurableSet_le continuous_const.measurable hc2.measurable).inter
    (measurableSet_lt hc2.measurable continuous_const.measurable))

lemma diffs_indR_cone (i : ZMod n) :
    diffs [-P.e (i - 1), P.e i] (indR (P.cone i)) = indR (P.rbox i) := by
  rw [diffs_cons, diffs_cons, diffs_nil]
  have hD : 0 < P.D i := P.det_e_pos i
  apply diff_diff_quadrant (α := P.L (i - 1)) (β := P.L i) hD hD
  · intro x; simp only [L, sub_right_comm x (P.e i), det_sub_right]; rfl
  · intro x; simp only [L, sub_right_comm x (P.e i), det_sub_right, det_self, sub_zero]
  · intro x; simp only [L, sub_neg_eq_add, add_sub_right_comm x (P.e (i - 1)), det_add_right,
      det_self, add_zero]
  · intro x
    simp only [L, sub_neg_eq_add, add_sub_right_comm x (P.e (i - 1)),
      det_add_right]
    rw [det_swap (P.e (i - 1)) (P.e i)]; unfold D; ring
  · intro x; exact indR_eq_ite Iff.rfl
  · intro x; exact indR_eq_ite Iff.rfl

/-- The polygon is contained in a compact parallelogram at `v 0`. -/
lemma carrier_subset_compact :
    P.carrier ⊆ (fun p => P.v 0 + linPair (P.e 0) (-P.e (0 - 1)) p) ''
      (Set.Icc 0 (P.area2 / P.D 0) ×ˢ Set.Icc 0 (P.area2 / P.D 0)) := by
  intro y hy
  have hDD := P.det_e_neg 0
  have hD : 0 < P.D 0 := P.det_e_pos 0
  have h1 : det (y - P.v 0) (-P.e (0 - 1)) = P.L (0 - 1) y := by
    rw [P.L_pred, det_neg_right, det_swap, neg_neg]
  have h2 : det (P.e 0) (y - P.v 0) = P.L 0 y := rfl
  refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩,
    (cramer_decomp (P.e 0) (-P.e (0 - 1)) (P.v 0) y (by rw [hDD]; exact hD.ne')).symm⟩
  · rw [hDD, h1]; exact div_nonneg (hy _) hD.le
  · rw [hDD, h1]; exact div_le_div_of_nonneg_right (P.L_le_area2 hy _) hD.le
  · rw [hDD, h2]; exact div_nonneg (hy _) hD.le
  · rw [hDD, h2]; exact div_le_div_of_nonneg_right (P.L_le_area2 hy _) hD.le

lemma measurableSet_carrier : MeasurableSet P.carrier := by
  have : P.carrier = ⋂ i, {x | 0 ≤ P.L i x} := by ext x; simp [carrier]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le continuous_const.measurable (P.continuous_L i).measurable

lemma indR_carrier_eq :
    indR P.carrier =
      (∑ i, indR (P.cone i) - ∑ i, indR (P.halfPlane i)) + fun _ => (1 : ℝ) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, indR]
  rw [P.indicator_identity x]
  push_cast
  ring

end Polygon

end Brion2D

/-! ## Rational polygons as real polygons -/

namespace Brion2D

/-- The inclusion `ℚ² → ℝ²`. -/
def castR (q : ℚ × ℚ) : ℝ × ℝ := ((q.1 : ℝ), (q.2 : ℝ))

lemma castR_sub (a b : ℚ × ℚ) : castR (a - b) = castR a - castR b :=
  Prod.ext (by simp [castR]) (by simp [castR])

lemma det_castR (a b : ℚ × ℚ) : det (castR a) (castR b) = ((det a b : ℚ) : ℝ) := by
  simp only [det, castR]; push_cast; ring

/-- A rational polygon, viewed in `ℝ²`. -/
def Polygon.toReal {n : ℕ} [NeZero n] (P : Polygon ℚ n) : Polygon ℝ n where
  v i := castR (P.v i)
  three_le := P.three_le
  convex i j h1 h2 := by
    rw [← castR_sub, ← castR_sub, det_castR]
    exact_mod_cast P.convex i j h1 h2

end Brion2D
