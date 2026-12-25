import Brion2D.Mu

/-!
# Moment generating series and the formal integral Brion theorem

For a function `f` on `ℝ²` we form its moment generating series
`M(f) = ∑ₖ tᵏ ∫ f(x) ⟨ξ,x⟩ᵏ/k! dx ∈ A⟦t⟧`,
the formal version of `∫ f(x) e^{t⟨ξ,x⟩} dx`. Identities between such series are checked
after substituting an arbitrary point `ξ = η` (`ps_ext`), which reduces them to identities of
one-variable real power series.

Since `M(f(· - v)) = E(v) M(f)`, the moment series is a difference-operator valuation with
values in `KK = Frac(A⟦t⟧)` (`fInt`, allowed directions `v ≠ 0`), and the abstract Brion theorem
gives the formal integral Brion theorem `Polygon.mom_brion`:
`M(P) = ∑ᵢ det(e_{i-1}, eᵢ) E(vᵢ) / (t⟨ξ,eᵢ⟩ · t⟨ξ,-e_{i-1}⟩)` in `KK`,
with no genericity condition on `ξ`.
-/

open PowerSeries MeasureTheory Set Finset Real

noncomputable section

namespace Brion2D

/-! ## Points, exponentials, and extensionality -/

/-- A point of `ℝ²` as a function `Fin 2 → ℝ`. -/
def pt (η : ℝ × ℝ) : Fin 2 → ℝ := ![η.1, η.2]

lemma eval_linG (η m : ℝ × ℝ) : MvPolynomial.eval (pt η) (linG m) = dot η m := by
  simp [linG, pt, dot]; ring

/-- Two series in `A⟦t⟧` agreeing at every point are equal. -/
theorem ps_ext {F G : PS} (h : ∀ η : ℝ × ℝ, ev (pt η) F = ev (pt η) G) : F = G := by
  refine PowerSeries.ext fun k => MvPolynomial.funext fun x => ?_
  have hx : x = pt (x 0, x 1) := by ext i; fin_cases i <;> rfl
  have := congrArg (coeff k) (h (x 0, x 1))
  simp only [ev, coeff_map] at this
  rw [hx]; exact this

/-- `E(m) = e^{t⟨ξ,m⟩}`. -/
def E (m : ℝ × ℝ) : PS := lscale (linG m) (exp ℝ)

lemma linG_add (m m' : ℝ × ℝ) : linG (m + m') = linG m + linG m' := by
  simp only [linG, Prod.fst_add, Prod.snd_add, map_add]; ring

lemma linG_neg (m : ℝ × ℝ) : linG (-m) = -linG m := by
  simp only [linG, Prod.fst_neg, Prod.snd_neg, map_neg]; ring

lemma linG_smul (r : ℝ) (m : ℝ × ℝ) : linG (r • m) = MvPolynomial.C r * linG m := by
  simp only [linG, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]; ring

lemma E_add (m m' : ℝ × ℝ) : E (m + m') = E m * E m' := by
  rw [E, E, E, lscale_exp_mul, linG_add]

lemma E_zero : E 0 = 1 := by
  rw [E, show linG 0 = 0 by simp [linG], lscale_zero_exp]

lemma E_mul_E_neg (m : ℝ × ℝ) : E m * E (-m) = 1 := by
  rw [← E_add, add_neg_cancel, E_zero]

lemma ev_E (η m : ℝ × ℝ) : ev (pt η) (E m) = rescale (dot η m) (exp ℝ) := by
  rw [E, ev_lscale, eval_linG]

/-- `F(y) = (e^y - 1)/y`. -/
def Fser : PowerSeries ℝ := mk fun n => 1 / (n + 1).factorial

lemma X_mul_Fser : X * Fser = exp ℝ - 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, map_sub, coeff_exp, coeff_one, if_neg (Nat.succ_ne_zero n)]
    simp [Fser]

lemma linG_ne_zero {m : ℝ × ℝ} (hm : m ≠ 0) : linG m ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (pt m)) h
  rw [eval_linG, map_zero, dot] at this
  apply hm
  have h1 : m.1 = 0 := by nlinarith [sq_nonneg m.1, sq_nonneg m.2]
  have h2 : m.2 = 0 := by nlinarith [sq_nonneg m.1, sq_nonneg m.2]
  exact Prod.ext h1 h2

lemma one_sub_E_ne_zero {m : ℝ × ℝ} (hm : m ≠ 0) : (1 : PS) - E m ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  rw [map_sub, coeff_one, E, coeff_lscale] at this
  simp [coeff_exp] at this
  exact linG_ne_zero hm this

/-! ## Moment series -/

/-- `f` times any continuous function is integrable. -/
def MomInt (f : ℝ × ℝ → ℝ) : Prop := ∀ g : ℝ × ℝ → ℝ, Continuous g → Integrable (fun x => f x * g x)

/-- The coefficient of `tᵏ` in `M(f)`: `∑ⱼ C(k,j)/k! (∫ f x₁ʲ x₂ᵏ⁻ʲ) ξ₀ʲ ξ₁ᵏ⁻ʲ`. -/
def momPoly (f : ℝ × ℝ → ℝ) (k : ℕ) : A :=
  ∑ j ∈ range (k + 1), MvPolynomial.C ((k.choose j : ℝ) / k.factorial *
    ∫ x, f x * (x.1 ^ j * x.2 ^ (k - j))) * (MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ (k - j))

/-- The moment generating series `M(f) = ∫ f(x) e^{t⟨ξ,x⟩} dx`. -/
def mom (f : ℝ × ℝ → ℝ) : PS := mk (momPoly f)

lemma ev_mom {f : ℝ × ℝ → ℝ} (hf : MomInt f) (η : ℝ × ℝ) :
    ev (pt η) (mom f) = mk fun k => ∫ x, f x * (dot η x ^ k / k.factorial) := by
  ext k
  simp only [ev, coeff_map, mom, coeff_mk, momPoly, map_sum, map_mul, MvPolynomial.eval_C,
    map_pow, MvPolynomial.eval_X]
  have hint : ∀ j ∈ range (k + 1), Integrable (fun x => f x * (x.1 ^ j * x.2 ^ (k - j))) :=
    fun j _ => hf _ (by fun_prop)
  have : ∀ x : ℝ × ℝ, f x * (dot η x ^ k / k.factorial) = ∑ j ∈ range (k + 1),
      ((k.choose j : ℝ) / k.factorial * (η.1 ^ j * η.2 ^ (k - j))) *
        (f x * (x.1 ^ j * x.2 ^ (k - j))) := by
    intro x
    rw [dot, add_pow, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp_rw [this]
  rw [integral_finsetSum _ fun j hj => (hint j hj).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  simp [pt]; ring

lemma MomInt.add {f g : ℝ × ℝ → ℝ} (hf : MomInt f) (hg : MomInt g) : MomInt (f + g) :=
  fun h hh => by
    convert (hf h hh).add (hg h hh) using 1; funext x; simp [add_mul]

lemma MomInt.neg {f : ℝ × ℝ → ℝ} (hf : MomInt f) : MomInt (-f) :=
  fun h hh => by
    convert (hf h hh).neg using 1; funext x; simp [neg_mul]

lemma momInt_zero : MomInt (0 : ℝ × ℝ → ℝ) := fun h _ => by simp

lemma MomInt.shift {f : ℝ × ℝ → ℝ} (hf : MomInt f) (v : ℝ × ℝ) : MomInt (fun x => f (x - v)) :=
  fun g hg => by
    have := (hf (fun y => g (y + v)) (hg.comp (continuous_id.add continuous_const))).comp_sub_right v
    simpa using this

lemma MomInt.diff {f : ℝ × ℝ → ℝ} (hf : MomInt f) (v : ℝ × ℝ) :
    MomInt (Brion2D.diff v f) := by
  have : Brion2D.diff v f = f + -(fun x => f (x - v)) := by
    funext x; simp [Brion2D.diff, sub_eq_add_neg]
  rw [this]; exact hf.add (hf.shift v).neg

lemma mom_add {f g : ℝ × ℝ → ℝ} (hf : MomInt f) (hg : MomInt g) :
    mom (f + g) = mom f + mom g := by
  apply ps_ext; intro η
  rw [map_add, ev_mom (hf.add hg), ev_mom hf, ev_mom hg]
  ext k
  simp only [coeff_mk, map_add, Pi.add_apply, add_mul]
  exact integral_add (hf _ (((continuous_dot η).pow k).div_const _)) (hg _ (((continuous_dot η).pow k).div_const _))

lemma mom_neg {f : ℝ × ℝ → ℝ} (hf : MomInt f) : mom (-f) = -mom f := by
  apply ps_ext; intro η
  rw [map_neg, ev_mom hf.neg, ev_mom hf]
  ext k
  simp only [coeff_mk, map_neg, Pi.neg_apply, neg_mul]
  exact integral_neg _

/-- Translation: `M(f(· - v)) = E(v) M(f)`. -/
theorem mom_shift {f : ℝ × ℝ → ℝ} (hf : MomInt f) (v : ℝ × ℝ) :
    mom (fun x => f (x - v)) = E v * mom f := by
  apply ps_ext; intro η
  rw [map_mul, ev_mom (hf.shift v), ev_mom hf, ev_E]
  ext k
  rw [coeff_mk, coeff_mul]
  have e1 : ∫ x, f (x - v) * (dot η x ^ k / k.factorial) =
      ∫ y, f y * ((dot η y + dot η v) ^ k / k.factorial) := by
    rw [← integral_sub_right_eq_self (fun y => f y * ((dot η y + dot η v) ^ k / k.factorial)) v]
    congr 1; funext x; rw [dot_sub, sub_add_cancel]
  rw [e1]
  have e2 : ∀ y : ℝ × ℝ, f y * ((dot η y + dot η v) ^ k / k.factorial) =
      ∑ p ∈ antidiagonal k, (dot η v ^ p.1 / p.1.factorial) *
        (f y * (dot η y ^ p.2 / p.2.factorial)) := by
    intro y
    rw [add_comm, add_pow, Finset.sum_div, Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hc : (k.choose j : ℝ) = k.factorial / (j.factorial * (k - j).factorial) := by
      rw [Nat.choose_eq_factorial_div_factorial (by omega)]
      rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial (by omega)) (by positivity)]
      push_cast; ring
    rw [hc]
    field_simp
  simp_rw [e2]
  rw [integral_finsetSum (antidiagonal k) (f := fun p y => dot η v ^ p.1 / (p.1.factorial : ℝ) *
    (f y * (dot η y ^ p.2 / p.2.factorial)))
    (fun p _ => (hf _ (((continuous_dot η).pow _).div_const _)).const_mul _)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, coeff_rescale, coeff_exp, coeff_mk]
  simp [div_eq_mul_inv]

lemma mom_diff {f : ℝ × ℝ → ℝ} (hf : MomInt f) (v : ℝ × ℝ) :
    mom (diff v f) = (1 - E v) * mom f := by
  have : diff v f = f + -(fun x => f (x - v)) := by funext x; simp [diff, sub_eq_add_neg]
  rw [this, mom_add hf (hf.shift v).neg, mom_neg (hf.shift v), mom_shift hf]
  ring

/-! ## Moments of a parallelogram -/

/-- Change of variables onto the unit square. -/
lemma setIntegral_para (c u w : ℝ × ℝ) (hD : det u w ≠ 0) (g : ℝ × ℝ → ℝ) :
    ∫ x in para c u w, g x =
      |det u w| * ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, g (c + linPair u w p) := by
  have hmeas : MeasurableSet (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
    measurableSet_Ico.prod measurableSet_Ico
  have hderiv : ∀ p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
      HasFDerivWithinAt (fun p => c + linPair u w p) (linPair u w)
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) p :=
    fun p _ => ((linPair u w).hasFDerivAt.const_add c).hasFDerivWithinAt
  have hinj : InjOn (fun p => c + linPair u w p) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
    intro p _ q _ h
    have h' : linPair u w p = linPair u w q := add_left_cancel h
    rw [linPair_apply, linPair_apply] at h'
    have e1 := congrArg Prod.fst h'
    have e2 := congrArg Prod.snd h'
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    have hD' : u.1 * w.2 - u.2 * w.1 ≠ 0 := hD
    refine Prod.ext ?_ ?_
    · apply mul_left_cancel₀ hD'; linear_combination w.2 * e1 - w.1 * e2
    · apply mul_left_cancel₀ hD'; linear_combination u.1 * e2 - u.2 * e1
  rw [para, Measure.volume_eq_prod,
    integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume) hmeas hderiv hinj]
  simp only [det_linPair, smul_eq_mul]
  rw [integral_const_mul]

lemma integral_Ico_eq_interval (g : ℝ → ℝ) : ∫ s in Set.Ico (0 : ℝ) 1, g s = ∫ s in (0 : ℝ)..1, g s := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one]

/-- `∫₀¹ (a + b s)ᵏ/k! ds = [tᵏ] e^{at} F(bt)`. -/
lemma integral_affine_pow (a b : ℝ) (k : ℕ) :
    ∫ s in Set.Ico (0 : ℝ) 1, (a + b * s) ^ k / k.factorial =
      coeff k (rescale a (exp ℝ) * rescale b Fser) := by
  rw [integral_Ico_eq_interval, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (rescale a (exp ℝ)) * coeff j (rescale b Fser))]
  have e : ∀ s : ℝ, (a + b * s) ^ k / k.factorial = ∑ m ∈ range (k + 1),
      (a ^ m * b ^ (k - m) * (k.choose m) / k.factorial) * s ^ (k - m) := by
    intro s
    rw [add_pow, Finset.sum_div]
    refine sum_congr rfl fun m _ => ?_
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum
    (f := fun m s => (a ^ m * b ^ (k - m) * (k.choose m) / k.factorial) * s ^ (k - m))
    (fun m _ => (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)]
  refine sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [intervalIntegral.integral_const_mul, integral_pow, coeff_rescale, coeff_rescale, coeff_exp,
    Fser, coeff_mk]
  have hc : (k.choose m : ℝ) = k.factorial / (m.factorial * (k - m).factorial) := by
    rw [Nat.choose_eq_factorial_div_factorial (by omega)]
    rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial (by omega)) (by positivity)]
    push_cast; ring
  rw [hc, show k - m + 1 = (k - m).succ by rfl, Nat.factorial_succ]
  simp
  field_simp

lemma indR_mul (S : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    (fun x => indR S x * g x) = S.indicator g := by
  funext x
  by_cases hx : x ∈ S
  · rw [indR, chi_of_mem hx, indicator_of_mem hx]; simp
  · rw [indR, chi_of_not_mem hx, indicator_of_notMem hx]; simp

lemma momInt_indR {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hSK : S ⊆ K) : MomInt (indR S) := fun g hg => by
  rw [indR_mul, integrable_indicator_iff hS]
  exact (hg.continuousOn.integrableOn_compact hK).mono_set hSK

lemma integrableOn_square {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
  (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

lemma integrableOn_Ico {g : ℝ → ℝ} (hg : Continuous g) : IntegrableOn g (Set.Ico (0 : ℝ) 1) :=
  (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

/-- Moments of a parallelogram:
`M(c + [0,1)u + [0,1)w) = |det(u,w)| E(c) F(t⟨ξ,u⟩) F(t⟨ξ,w⟩)`. -/
theorem mom_para (c u w : ℝ × ℝ) (hD : det u w ≠ 0) (hmeas : MeasurableSet (para c u w)) :
    mom (indR (para c u w)) = PowerSeries.C (MvPolynomial.C |det u w|) * E c *
      lscale (linG u) Fser * lscale (linG w) Fser := by
  have hint : MomInt (indR (para c u w)) :=
    momInt_indR hmeas (isCompact_closed_para u w c 1) (para_subset_closed _ _ _)
  apply ps_ext; intro η
  rw [ev_mom hint]
  simp only [map_mul, ev_C, MvPolynomial.eval_C, ev_E, ev_lscale, eval_linG]
  refine PowerSeries.ext fun k => ?_
  rw [coeff_mk]
  set a := dot η c
  set b := dot η u
  set d := dot η w
  have e0 : ∫ x, indR (para c u w) x * (dot η x ^ k / k.factorial) =
      |det u w| * ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
        (a + b * p.1 + d * p.2) ^ k / k.factorial := by
    rw [indR_mul, integral_indicator hmeas, setIntegral_para c u w hD]
    congr 1
    refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun p _ => ?_
    simp only [linPair_apply, dot_add, dot_smul, a, b, d]
    ring_nf
  rw [e0, Measure.volume_eq_prod, setIntegral_prod _ (by
    rw [← Measure.volume_eq_prod]; exact integrableOn_square (by fun_prop))]
  have inner : ∀ s : ℝ, ∫ t in Set.Ico (0 : ℝ) 1, (a + b * (s, t).1 + d * (s, t).2) ^ k /
      k.factorial = ∑ q ∈ antidiagonal k,
        ((a + b * s) ^ q.1 / q.1.factorial) * coeff q.2 (rescale d Fser) := by
    intro s
    simp only
    rw [integral_affine_pow, coeff_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [coeff_rescale, coeff_exp]; simp [div_eq_mul_inv]
  simp_rw [inner]
  rw [integral_finsetSum _ fun q _ => (integrableOn_Ico (by fun_prop)).mul_const _]
  rw [show PowerSeries.C |det u w| * rescale a (exp ℝ) * rescale b Fser * rescale d Fser =
      PowerSeries.C |det u w| * ((rescale a (exp ℝ) * rescale b Fser) * rescale d Fser) by ring,
    coeff_C_mul, coeff_mul]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [integral_mul_const, integral_affine_pow]

/-! ## The formal exponential valuation -/

lemma algebraMap_ne_zero' {p : PS} (hp : p ≠ 0) : algebraMap PS KK p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective PS KK)).mpr hp

lemma div_eq_div_of_mul {a b c d : PS} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    algebraMap PS KK a / algebraMap PS KK b = algebraMap PS KK c / algebraMap PS KK d := by
  rw [div_eq_div_iff (algebraMap_ne_zero' hb) (algebraMap_ne_zero' hd), ← map_mul, ← map_mul, h]

/-- The moment series `f ↦ M(f) ∈ KK` as a difference-operator valuation; its extension is the
formal exponential valuation `I(f)`. -/
def fInt : DiffVal (ℝ × ℝ) ℝ KK where
  good := MomInt
  T f := algebraMap PS KK (mom f)
  ε v := algebraMap PS KK (E v)
  ok v := v ≠ 0
  good_zero := momInt_zero
  good_add := MomInt.add
  good_neg := MomInt.neg
  good_diff v h := h.diff v
  T_add hf hg := by rw [mom_add hf hg, map_add]
  T_diff v hf := by rw [mom_diff hf v, map_mul, map_sub, map_one]
  ok_den hv := by
    rw [← map_one (algebraMap PS KK), ← map_sub]; exact algebraMap_ne_zero' (one_sub_E_ne_zero hv)

/-! ## Formal integral Brion -/

/-- `t ⟨ξ, m⟩`. -/
def tl (m : ℝ × ℝ) : PS := X * PowerSeries.C (linG m)

lemma E_sub_one (m : ℝ × ℝ) : E m - 1 = tl m * lscale (linG m) Fser := by
  have := congrArg (lscale (linG m)) X_mul_Fser
  rw [lscale_mul, lscale_sub, lscale_one] at this
  rw [E, ← this, tl]
  congr 1
  simp [lscale, rescale_X, mul_comm]

lemma tl_ne_zero {m : ℝ × ℝ} (hm : m ≠ 0) : tl m ≠ 0 :=
  mul_ne_zero X_ne_zero (fun h => linG_ne_zero hm (by simpa using congrArg (coeff 0) h))

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℝ n)

lemma momInt_indR_rbox (i : ZMod n) : MomInt (indR (P.rbox i)) :=
  momInt_indR (P.measurableSet_rbox i) (isCompact_closed_para (P.e i) (-P.e (i - 1)) (P.v i) 1)
    (by rw [P.rbox_eq_para]; exact para_subset_closed _ _ _)

lemma momInt_indR_carrier : MomInt (indR P.carrier) :=
  momInt_indR P.measurableSet_carrier (isCompact_closed_para _ _ _ _) P.carrier_subset_compact

/-- The formal valuation of the tangent cone at `vᵢ`:
`I(Cᵢ) = det(e_{i-1}, eᵢ) E(vᵢ) / (t⟨ξ,eᵢ⟩ · t⟨ξ,-e_{i-1}⟩)`. -/
theorem fInt_cone (i : ZMod n) :
    fInt.val (indR (P.cone i)) =
      algebraMap PS KK (PowerSeries.C (MvPolynomial.C (P.D i)) * E (P.v i)) /
        algebraMap PS KK (tl (P.e i) * tl (-P.e (i - 1))) := by
  have h1 := P.e_ne_zero i
  have h2 : -P.e (i - 1) ≠ 0 := neg_ne_zero.mpr (P.e_ne_zero _)
  have hD := P.det_e_neg i
  have hDpos : 0 < P.D i := P.det_e_pos i
  have hmeas : MeasurableSet (para (P.v i) (P.e i) (-P.e (i - 1))) := by
    rw [← P.rbox_eq_para]; exact P.measurableSet_rbox i
  rw [fInt.val_eq _ (fInt.ok_pair h2 h1) (by rw [P.diffs_indR_cone i]; exact P.momInt_indR_rbox i),
    P.diffs_indR_cone i]
  simp only [DiffVal.den_cons, DiffVal.den_nil, mul_one]
  change algebraMap PS KK (mom _) / ((1 - algebraMap PS KK (E _)) * (1 - algebraMap PS KK (E _))) = _
  rw [P.rbox_eq_para, mom_para _ _ _ (by rw [hD]; exact hDpos.ne') hmeas, hD, abs_of_pos hDpos,
    ← map_one (algebraMap PS KK), ← map_sub, ← map_sub, ← map_mul]
  apply div_eq_div_of_mul (mul_ne_zero (one_sub_E_ne_zero h2) (one_sub_E_ne_zero h1))
    (mul_ne_zero (tl_ne_zero h1) (tl_ne_zero h2))
  have e1 : (1 : PS) - E (P.e i) = -(tl (P.e i) * lscale (linG (P.e i)) Fser) := by
    rw [← E_sub_one]; ring
  have e2 : (1 : PS) - E (-P.e (i - 1)) =
      -(tl (-P.e (i - 1)) * lscale (linG (-P.e (i - 1))) Fser) := by
    rw [← E_sub_one]; ring
  rw [e1, e2]
  ring

/-- **Formal integral Brion theorem**: in `KK`,
`M(P) = ∑ᵢ det(e_{i-1}, eᵢ) E(vᵢ) / (t⟨ξ,eᵢ⟩ · t⟨ξ,-e_{i-1}⟩)`. -/
theorem mom_brion :
    algebraMap PS KK (mom (indR P.carrier)) =
      ∑ i, algebraMap PS KK (PowerSeries.C (MvPolynomial.C (P.D i)) * E (P.v i)) /
        algebraMap PS KK (tl (P.e i) * tl (-P.e (i - 1))) := by
  rw [show algebraMap PS KK _ = _ from (fInt.val_of_good P.momInt_indR_carrier).symm,
    fInt.val_brion P.indR_carrier_eq (fun i => ⟨[-P.e (i - 1), P.e i],
      fInt.ok_pair (show -P.e (i - 1) ≠ 0 from neg_ne_zero.mpr (P.e_ne_zero _)) (P.e_ne_zero i),
      by rw [P.diffs_indR_cone i]; exact P.momInt_indR_rbox i⟩)
      (fun i => ⟨_, P.e_ne_zero i, P.diff_indR_halfPlane i⟩) (P.e_ne_zero 0)]
  exact Finset.sum_congr rfl fun i _ => P.fInt_cone i

end Polygon

end Brion2D
