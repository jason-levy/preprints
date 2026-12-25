import Brion2D.EM

/-!
# Pick's theorem from `∑ᵥ μᵥ = 1`

For a convex lattice polygon and any complement map, the vertex functions satisfy
`∑ᵢ μ_{vᵢ} = 1` as formal power series (`Polygon.sum_muV`). Pick's theorem is the constant term of
the local Euler–Maclaurin formula with `h = 1` (`Polygon.pick`).

The proof is algebraic. For a lattice cone `K = cone(a, b)` at the origin (`det(a,b) > 0`) we define
`μ(K) ∈ KK` by `S(K) = μ(K) + μ_a I(ray a) + μ_b I(ray b) + I(K)`, i.e.
`μ(a,b) = S(a,b) + φ(a)/t⟨ξ,a⟩ + φ(-b)/t⟨ξ,b⟩ - det(a,b)/(t⟨ξ,a⟩ t⟨ξ,b⟩)`, where `φ(u)` is the edge
function of the line `ℝu` seen from its left. Two identities of indicator functions on `ℤ²`,
`[K] = [K₁] + [K₂] - [ray]` and `[T] + [T'] = [half-plane] + [ray]`, give the subdivision
identity (S) and the half-plane identity (H) for `μ`. Fixing a direction `d`, a function `G` with
`G(u) = G(-u)` makes `μ(cone(a,b)) = G(a) - G(b) + κ(a,b)`; summing over the tangent cones of the
polygon, the `G`'s telescope and the `κ`'s count the sign changes of `det(uᵢ, d)`, of which
there is exactly one.
-/

open PowerSeries Finset

noncomputable section

namespace Brion2D

/-! ## Integer determinant identities -/

lemma detZ_neg_left (a b : Lat) : detZ (-a) b = -detZ a b := by simp [detZ]; ring
lemma detZ_neg_right (a b : Lat) : detZ a (-b) = -detZ a b := by simp [detZ]; ring
lemma detZ_swap (a b : Lat) : detZ b a = -detZ a b := by simp [detZ]; ring
/-- The three-term (Plücker) relation `det(a,x)det(c,b) = det(a,c)det(x,b) + det(a,b)det(c,x)`. -/
lemma detZ_plucker (a b c x : Lat) :
    detZ a x * detZ c b = detZ a c * detZ x b + detZ a b * detZ c x := by simp [detZ]; ring

lemma ne_zero_of_detZ_pos {a b : Lat} (h : 0 < detZ a b) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨by rintro rfl; simp [detZ] at h, by rintro rfl; simp [detZ] at h⟩

lemma gcd_neg {c : Lat} (hc : Int.gcd c.1 c.2 = 1) : Int.gcd (-c).1 (-c).2 = 1 := by
  simpa using hc

/-! ## Lattice cones, rays and half-planes at the origin -/


/-- The lattice cone `cone(a, b) = {x : det(x,b) ≥ 0, det(a,x) ≥ 0}` (for `det(a,b) > 0`). -/
def coneF (a b : Lat) : Lat → ℚ := fun x => if 0 ≤ detZ x b ∧ 0 ≤ detZ a x then 1 else 0

open Classical in
/-- The lattice ray `ℕ c`. -/
def rayF (c : Lat) : Lat → ℚ := fun x => if ∃ k : ℤ, 0 ≤ k ∧ x = k • c then 1 else 0

/-- The closed lattice half-plane to the left of `u`. -/
def hpF (u : Lat) : Lat → ℚ := fun x => if 0 ≤ detZ u x then 1 else 0

/-- The lattice points of the half-open fundamental parallelogram `[0,1) a + [0,1) b`. -/
def boxSetZ (a b : Lat) : Set Lat :=
  {x | (0 ≤ detZ x b ∧ detZ x b < detZ a b) ∧ (0 ≤ detZ a x ∧ detZ a x < detZ a b)}

lemma boxSetZ_finite (a b : Lat) : (boxSetZ a b).Finite := by
  by_cases hD : 0 < detZ a b
  · have hdet : det (toQ a) (toQ b) ≠ 0 := by rw [det_toQ]; exact_mod_cast hD.ne'
    apply (finite_strip _ _ 0 hdet (detZ a b)).subset
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [Set.mem_setOf_eq, sub_zero, det_toQ]
    constructor
    · exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
    · rw [detZ_swap x b, Int.cast_neg, abs_neg]; exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
  · convert Set.finite_empty
    ext x
    simp only [boxSetZ, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    omega

/-- The box as a `Finset`. -/
def boxZ (a b : Lat) : Finset Lat := (boxSetZ_finite a b).toFinset

lemma mem_boxZ {a b x : Lat} : x ∈ boxZ a b ↔
    (0 ≤ detZ x b ∧ detZ x b < detZ a b) ∧ (0 ≤ detZ a x ∧ detZ a x < detZ a b) := by
  simp [boxZ, boxSetZ]

/-- Its indicator. -/
def boxF (a b : Lat) : Lat → ℚ := fun x => if x ∈ boxZ a b then 1 else 0

lemma finSupp_boxF (a b : Lat) : FinSupp (boxF a b) := by
  apply (boxZ a b).finite_toSet.subset
  intro x hx
  by_contra h
  exact hx (by simp [boxF, show x ∉ boxZ a b from fun hh => h (Finset.mem_coe.mpr hh)])

lemma toFinset_boxF (a b : Lat) : (finSupp_boxF a b).toFinset = boxZ a b := by
  ext x
  rw [Set.Finite.mem_toFinset, Function.mem_support]
  unfold boxF
  split_ifs with h <;> simp [h]

lemma diffs_coneF {a b : Lat} (hD : 0 < detZ a b) : diffs [b, a] (coneF a b) = boxF a b := by
  apply diffs_quadrant hD (s₁ := 0) (s₂ := 0)
  · intro x; simp only [coneF, sub_zero]; exact ite_iff (by norm_cast)
  · intro x; simp only [boxF, mem_boxZ, sub_zero]; exact ite_iff (by norm_cast)

lemma admissible_coneF {a b : Lat} (hD : 0 < detZ a b) : Admissible (coneF a b) := by
  refine ⟨[b, a], ?_, by rw [diffs_coneF hD]; exact finSupp_boxF a b⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  exacts [(ne_zero_of_detZ_pos hD).2, (ne_zero_of_detZ_pos hD).1]

/-- The indicator of the origin. -/
def deltaF : Lat → ℚ := fun x => if x = 0 then 1 else 0

lemma finSupp_deltaF : FinSupp deltaF := by
  apply (Set.finite_singleton (0 : Lat)).subset
  intro x hx
  by_contra h
  exact hx (by simp [deltaF, show x ≠ 0 from h])

lemma smul_eq_zero_lat {k : ℤ} {c : Lat} (hc : c ≠ 0) (h : k • c = 0) : k = 0 := by
  rcases smul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h hc

lemma diff_rayF {c : Lat} (hc : c ≠ 0) : diff c (rayF c) = deltaF := by
  funext x
  simp only [diff, rayF, deltaF]
  by_cases hx : x = 0
  · subst hx
    rw [if_pos ⟨0, le_rfl, by simp⟩, if_neg, if_pos rfl]
    · norm_num
    rintro ⟨k, hk, hk'⟩
    have : (k + 1) • c = 0 := by rw [add_smul, one_smul, ← hk', zero_sub, neg_add_cancel]
    have := smul_eq_zero_lat hc this
    omega
  · have e : (∃ k : ℤ, 0 ≤ k ∧ x = k • c) ↔ (∃ k : ℤ, 0 ≤ k ∧ x - c = k • c) := by
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk0 : k ≠ 0 := by rintro rfl; exact hx (zero_smul _ _)
        exact ⟨k - 1, by omega, by rw [sub_smul, one_smul]⟩
      · rintro ⟨k, hk, hk'⟩
        exact ⟨k + 1, by omega, by rw [add_smul, one_smul, ← hk', sub_add_cancel]⟩
    rw [if_neg hx]
    by_cases h : ∃ k : ℤ, 0 ≤ k ∧ x = k • c
    · rw [if_pos h, if_pos (e.mp h)]; norm_num
    · rw [if_neg h, if_neg (fun h' => h (e.mpr h'))]; norm_num

lemma admissible_rayF {c : Lat} (hc : c ≠ 0) : Admissible (rayF c) :=
  ⟨[c], by simpa using hc, by
    show FinSupp (diff c (rayF c)); rw [diff_rayF hc]; exact finSupp_deltaF⟩

lemma diff_hpF (u : Lat) : diff u (hpF u) = 0 := by
  funext x
  simp [diff, hpF, detZ_sub_right, detZ_self]

/-- For primitive `c` and `det(a, c) > 0`, the lattice ray `ℕ c` is `{det(x,c) = 0, det(a,x) ≥ 0}`. -/
lemma mem_ray_iff {a c : Lat} (hc : Int.gcd c.1 c.2 = 1) (hac : 0 < detZ a c) (x : Lat) :
    (∃ k : ℤ, 0 ≤ k ∧ x = k • c) ↔ detZ x c = 0 ∧ 0 ≤ detZ a x := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [detZ_swap, detZ_smul_right, detZ_self, mul_zero, neg_zero]
    · rw [detZ_smul_right]; exact mul_nonneg hk hac.le
  · rintro ⟨h1, h2⟩
    obtain ⟨k, rfl⟩ := detZ_ker hc (by rw [detZ_swap, h1, neg_zero])
    rw [detZ_smul_right] at h2
    exact ⟨k, nonneg_of_mul_nonneg_left h2 hac, rfl⟩

open Classical in
/-- **Subdivision of a cone** on `ℤ²`: `[cone(a,b)] = [cone(a,c)] + [cone(c,b)] - [ℕ c]`. -/
lemma coneF_subdiv {a b c : Lat} (hc : Int.gcd c.1 c.2 = 1) (hab : 0 < detZ a b)
    (hac : 0 < detZ a c) (hcb : 0 < detZ c b) :
    coneF a b = coneF a c + coneF c b - rayF c := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, coneF, rayF]
  have hpl := detZ_plucker a b c x
  have hcx : detZ c x = -detZ x c := detZ_swap x c
  rw [ite_iff (mem_ray_iff hc hac x), hcx]
  set p := detZ x b
  set q := detZ a x
  set r := detZ x c
  rw [hcx] at hpl
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [if_neg (show ¬(0 ≤ r ∧ 0 ≤ q) by omega), if_neg (show ¬(r = 0 ∧ 0 ≤ q) by omega),
      ite_iff (show 0 ≤ p ∧ 0 ≤ q ↔ 0 ≤ p ∧ 0 ≤ -r from
        ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by nlinarith [mul_nonneg hac.le h.1]⟩⟩)]
    ring
  · rw [hr] at hpl ⊢
    have e : 0 ≤ p ↔ 0 ≤ q := ⟨fun h => by nlinarith [mul_nonneg hac.le h],
      fun h => by nlinarith [mul_nonneg hcb.le h]⟩
    rw [ite_iff (show 0 ≤ p ∧ 0 ≤ q ↔ 0 ≤ (0 : ℤ) ∧ 0 ≤ q by omega),
      ite_iff (show 0 ≤ p ∧ 0 ≤ -(0 : ℤ) ↔ 0 ≤ (0 : ℤ) ∧ 0 ≤ q by omega),
      ite_iff (show (0 : ℤ) = 0 ∧ 0 ≤ q ↔ 0 ≤ (0 : ℤ) ∧ 0 ≤ q by omega)]
    ring
  · rw [if_neg (show ¬(0 ≤ p ∧ 0 ≤ -r) by omega), if_neg (show ¬(r = 0 ∧ 0 ≤ q) by omega),
      ite_iff (show 0 ≤ p ∧ 0 ≤ q ↔ 0 ≤ r ∧ 0 ≤ q from
        ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by nlinarith [mul_nonneg hcb.le h.2], h.2⟩⟩)]
    ring

open Classical in
/-- **Two cones filling a half-plane** on `ℤ²`:
`[cone(u,v)] + [cone(v,-u)] = [det(u,·) ≥ 0] + [ℕ v]`. -/
lemma coneF_halfPlane {u v : Lat} (hv : Int.gcd v.1 v.2 = 1) (huv : 0 < detZ u v) :
    coneF u v + coneF v (-u) = hpF u + rayF v := by
  funext x
  simp only [Pi.add_apply, coneF, rayF, hpF]
  have h1 : detZ x (-u) = detZ u x := by rw [detZ_neg_right, detZ_swap, neg_neg]
  rw [ite_iff (mem_ray_iff hv huv x), h1, detZ_swap x v]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-! ## Generating functions in `KK` -/

/-- `S(cone(a,b)) ∈ KK`. -/
def SK (a b : Lat) : KK :=
  algebraMap PS KK (∑ x ∈ boxZ a b, E (cR x)) /
    algebraMap PS KK ((1 - E (cR b)) * (1 - E (cR a)))

/-- `S(ℕ c) = 1/(1 - e^{t⟨ξ,c⟩}) ∈ KK`. -/
def RK (c : Lat) : KK := 1 / algebraMap PS KK (1 - E (cR c))

lemma epsVal_coneF {a b : Lat} (hD : 0 < detZ a b) : epsVal.val (coneF a b) = SK a b := by
  rw [epsVal.val_eq _ (epsVal.ok_pair (ne_zero_of_detZ_pos hD).2 (ne_zero_of_detZ_pos hD).1)
    (by rw [diffs_coneF hD]; exact finSupp_boxF a b), diffs_coneF hD,
    epsVal_T (finSupp_boxF a b) (fun x => by unfold boxF; split_ifs <;> simp), epsVal_den,
    toFinset_boxF]
  rfl

lemma epsVal_rayF {c : Lat} (hc : c ≠ 0) : epsVal.val (rayF c) = RK c := by
  have hδ : finSupp_deltaF.toFinset = {0} := by
    ext x
    rw [Set.Finite.mem_toFinset, Function.mem_support, Finset.mem_singleton]
    unfold deltaF; split_ifs with h <;> simp [h]
  rw [epsVal.val_eq [c] (epsVal.ok_single hc) (by
      show FinSupp (diff c (rayF c)); rw [diff_rayF hc]; exact finSupp_deltaF),
    show diffs [c] (rayF c) = deltaF from diff_rayF hc,
    epsVal_T finSupp_deltaF (fun x => by unfold deltaF; split_ifs <;> simp), hδ, sum_singleton,
    cR_zero, E_zero, map_one, DiffVal.den_cons, DiffVal.den_nil, mul_one, RK, map_sub, map_one]
  change 1 / (1 - algebraMap PS KK (epsHom (zz c))) = _
  rw [epsHom_zz]

/-- (S) for the generating functions. -/
theorem SK_subdiv {a b c : Lat} (hc : Int.gcd c.1 c.2 = 1) (hab : 0 < detZ a b)
    (hac : 0 < detZ a c) (hcb : 0 < detZ c b) :
    SK a b = SK a c + SK c b - RK c := by
  have hc0 := (ne_zero_of_detZ_pos hac).2
  have h := congrArg epsVal.val (coneF_subdiv hc hab hac hcb)
  rwa [epsVal.val_sub (epsVal.adm_add (admissible_coneF hac) (admissible_coneF hcb))
      (admissible_rayF hc0), epsVal.val_add (admissible_coneF hac) (admissible_coneF hcb),
    epsVal_coneF hab, epsVal_coneF hac, epsVal_coneF hcb, epsVal_rayF hc0] at h

/-- (H) for the generating functions. -/
theorem SK_halfPlane {u v : Lat} (hv : Int.gcd v.1 v.2 = 1) (huv : 0 < detZ u v) :
    SK u v + SK v (-u) = RK v := by
  have hvu : 0 < detZ v (-u) := by rw [detZ_neg_right, detZ_swap]; omega
  obtain ⟨hu, hv0⟩ := ne_zero_of_detZ_pos huv
  have h := congrArg epsVal.val (coneF_halfPlane hv huv)
  rwa [epsVal.val_add (admissible_coneF huv) (admissible_coneF hvu),
    epsVal.val_add (epsVal.adm_of_invariant hu (diff_hpF u)) (admissible_rayF hv0),
    epsVal.val_eq_zero_of_invariant hu (diff_hpF u), zero_add, epsVal_coneF huv, epsVal_coneF hvu,
    epsVal_rayF hv0] at h

/-! ## The Bernoulli series `B₀` in `KK` -/

lemma lscale_X (ℓ : A) : lscale ℓ X = X * PowerSeries.C ℓ := by
  simp [lscale, rescale_X, mul_comm]

lemma X_C_ne_zero {ℓ : A} (hℓ : ℓ ≠ 0) : X * PowerSeries.C ℓ ≠ 0 :=
  mul_ne_zero X_ne_zero (fun h => hℓ (by simpa using congrArg (coeff 0) h))

lemma one_sub_lscale_exp_ne_zero {ℓ : A} (hℓ : ℓ ≠ 0) : (1 : PS) - lscale ℓ (exp ℝ) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  rw [map_sub, coeff_one, coeff_lscale] at this
  simp [coeff_exp] at this
  exact hℓ this

lemma Bser_field {F : Type*} [Field F] {x e e' B : F} (hx : x ≠ 0) (he : 1 - e ≠ 0)
    (h : (1 - x * B) * (e - 1) = x * e') : B = 1 / x + e' / (1 - e) := by
  rw [div_add_div _ _ hx he, eq_div_iff (mul_ne_zero hx he)]
  linear_combination h

lemma lscale_rescale_exp (ℓ : A) (τ : ℝ) :
    lscale ℓ (rescale τ (exp ℝ)) = lscale (MvPolynomial.C τ * ℓ) (exp ℝ) := by
  ext k : 1
  simp only [coeff_lscale, coeff_rescale, map_mul, map_pow, mul_pow]
  ring

/-- `B_τ(ℓ) = 1/(tℓ) + e^{τ t ℓ}/(1 - e^{tℓ})` in `KK`: the series `Bser τ` is the function `μ`
of a half-line, written as a fraction. -/
lemma Bser_KK (τ : ℝ) {ℓ : A} (hℓ : ℓ ≠ 0) :
    algebraMap PS KK (lscale ℓ (Bser τ)) =
      1 / algebraMap PS KK (X * PowerSeries.C ℓ) +
        algebraMap PS KK (lscale (MvPolynomial.C τ * ℓ) (exp ℝ)) /
          algebraMap PS KK (1 - lscale ℓ (exp ℝ)) := by
  have h := congrArg (lscale ℓ) (Bser_spec τ)
  rw [lscale_mul, lscale_sub, lscale_one, lscale_mul, lscale_X, lscale_sub, lscale_one,
    lscale_mul, lscale_X, lscale_rescale_exp] at h
  rw [map_sub, map_one]
  apply Bser_field (algebraMap_ne_zero' (X_C_ne_zero hℓ))
  · rw [← map_one (algebraMap PS KK), ← map_sub]
    exact algebraMap_ne_zero' (one_sub_lscale_exp_ne_zero hℓ)
  · have h' := congrArg (algebraMap PS KK) h
    simp only [map_mul, map_sub, map_one] at h' ⊢
    exact h'

/-- `B₀(ℓ) = 1/(tℓ) + 1/(1 - e^{tℓ})` in `KK`. -/
lemma B0_KK {ℓ : A} (hℓ : ℓ ≠ 0) :
    algebraMap PS KK (lscale ℓ (Bser 0)) =
      1 / algebraMap PS KK (X * PowerSeries.C ℓ) +
        1 / algebraMap PS KK (1 - lscale ℓ (exp ℝ)) := by
  rw [Bser_KK 0 hℓ, map_zero, zero_mul, lscale_zero_exp, map_one]

lemma pair_field {F : Type*} [Field F] {x e e' : F} (h1 : 1 - e ≠ 0)
    (h2 : 1 - e' ≠ 0) (hee : e * e' = 1) :
    1 / x + 1 / (1 - e) + (1 / -x + 1 / (1 - e')) = 1 := by
  have : 1 / (1 - e) + 1 / (1 - e') = 1 := by
    rw [div_add_div _ _ h1 h2, div_eq_one_iff_eq (mul_ne_zero h1 h2)]
    linear_combination -hee
  rw [div_neg]
  linear_combination this

/-- `B₀(y) + B₀(-y) = 1`. -/
lemma B0_pair {ℓ : A} (hℓ : ℓ ≠ 0) : lscale ℓ (Bser 0) + lscale (-ℓ) (Bser 0) = 1 := by
  apply IsFractionRing.injective PS KK
  rw [map_add, map_one, B0_KK hℓ, B0_KK (neg_ne_zero.mpr hℓ), map_neg, mul_neg, map_neg,
    map_sub, map_one, map_sub, map_one]
  refine pair_field ?_ ?_ ?_
  · rw [← map_one (algebraMap PS KK), ← map_sub]
    exact algebraMap_ne_zero' (one_sub_lscale_exp_ne_zero hℓ)
  · rw [← map_one (algebraMap PS KK), ← map_sub]
    exact algebraMap_ne_zero' (one_sub_lscale_exp_ne_zero (neg_ne_zero.mpr hℓ))
  · rw [← map_mul, lscale_exp_mul, add_neg_cancel, lscale_zero_exp, map_one]

/-! ## Edge functions and `μ` of a lattice cone at the origin -/

/-- The linear form `⟨ξ, w⟩ / det(u, w)`. -/
def hl (u w : ℝ × ℝ) : A := MvPolynomial.C (1 / det u w) * linG w

lemma hl_smul_right (u w : ℝ × ℝ) {s : ℝ} (hs : s ≠ 0) : hl u (s • w) = hl u w := by
  unfold hl
  rw [det_smul_right, linG_smul, ← mul_assoc, ← map_mul, one_div, one_div, mul_inv_rev,
    inv_mul_cancel_right₀ hs]

lemma hl_neg_left (u w : ℝ × ℝ) : hl (-u) w = -hl u w := by
  unfold hl
  rw [show det (-u) w = -det u w by simp [det]; ring, one_div_neg_eq_neg_one_div, map_neg,
    neg_mul]

lemma hl_ne_zero {u w : ℝ × ℝ} (hd : det u w ≠ 0) : hl u w ≠ 0 := by
  have hw : w ≠ 0 := by rintro rfl; simp [det] at hd
  refine mul_ne_zero (fun h => one_div_ne_zero hd ?_) (linG_ne_zero hw)
  exact MvPolynomial.C_injective _ _ (h.trans (map_zero _).symm)

lemma cR_neg (x : Lat) : cR (-x) = -cR x := by
  rw [cR, toQ_neg, Polygon.castR_neg]; rfl

lemma toQ_ne_zero {p : Lat} (hp : p ≠ 0) : toQ p ≠ 0 := fun h =>
  cR_ne_zero hp (by rw [cR, h]; simp [castR])

variable (cm : ComplementMap)

/-- The edge function `φ(u) = B₀(⟨ξ,w⟩/det(u,w))` of the line `ℝu` with the region on the left of
`u`, `w` the chosen complement. -/
def phiS (p : Lat) : PS := lscale (hl (cR p) (castR (cm.c (toQ p)))) (Bser 0)

/-- `β(c) = B₀(⟨ξ, c⟩)`, the series `S(ℕc) + I(ℕc)` of a lattice ray. -/
def betaS (c : Lat) : PS := lscale (linG (cR c)) (Bser 0)

/-- `t⟨ξ, c⟩` in `KK`. -/
def lK (c : Lat) : KK := algebraMap PS KK (tl (cR c))

lemma lK_ne_zero {c : Lat} (hc : c ≠ 0) : lK c ≠ 0 :=
  algebraMap_ne_zero' (tl_ne_zero (cR_ne_zero hc))

lemma lK_neg (c : Lat) : lK (-c) = -lK c := by rw [lK, cR_neg, tl_neg, map_neg]; rfl

/-- The two sides of a line: `φ(u) + φ(-u) = 1`. -/
lemma phiS_pair {p : Lat} (hp : p ≠ 0) : phiS cm p + phiS cm (-p) = 1 := by
  have htq := toQ_ne_zero hp
  obtain ⟨s, hs, hcs⟩ := cm.line_invariant (toQ p) (-1) htq (by norm_num)
  have hdet : det (cR p) (castR (cm.c (toQ p))) ≠ 0 := by
    rw [cR, det_castR]; exact_mod_cast cm.transverse _ htq
  unfold phiS
  rw [show toQ (-p) = (-1 : ℚ) • toQ p by rw [toQ_neg, neg_one_smul], hcs, Polygon.castR_smul,
    hl_smul_right _ _ (by exact_mod_cast hs), cR_neg, hl_neg_left]
  exact B0_pair (hl_ne_zero hdet)

lemma betaS_pair {c : Lat} (hc : c ≠ 0) : betaS c + betaS (-c) = 1 := by
  unfold betaS
  rw [cR_neg, linG_neg]
  exact B0_pair (linG_ne_zero (cR_ne_zero hc))

lemma betaS_KK {c : Lat} (hc : c ≠ 0) : algebraMap PS KK (betaS c) = RK c + 1 / lK c := by
  rw [betaS, B0_KK (linG_ne_zero (cR_ne_zero hc)), add_comm]; rfl

/-- `μ(cone(a, b)) ∈ KK`, defined by
`S(K) = μ(K) + φ(a) I(ℕa) + φ(-b) I(ℕb) + I(K)` with `I(ℕc) = -1/t⟨ξ,c⟩` and
`I(K) = det(a,b)/(t⟨ξ,a⟩ t⟨ξ,b⟩)`. -/
def muK (a b : Lat) : KK :=
  SK a b + algebraMap PS KK (phiS cm a) / lK a + algebraMap PS KK (phiS cm (-b)) / lK b -
    algebraMap PS KK (PowerSeries.C (MvPolynomial.C (detZ a b : ℝ))) / (lK a * lK b)

lemma tl_add (m m' : ℝ × ℝ) : tl (m + m') = tl m + tl m' := by
  rw [tl, tl, tl, linG_add, map_add, mul_add]

/-- Additivity of the integrals: `det(a,b) ⟨ξ,c⟩ = det(c,b) ⟨ξ,a⟩ + det(a,c) ⟨ξ,b⟩`. -/
lemma lK_cramer (a b c : Lat) :
    algebraMap PS KK (PowerSeries.C (MvPolynomial.C (detZ a b : ℝ))) * lK c =
      algebraMap PS KK (PowerSeries.C (MvPolynomial.C (detZ c b : ℝ))) * lK a +
        algebraMap PS KK (PowerSeries.C (MvPolynomial.C (detZ a c : ℝ))) * lK b := by
  have hv : (detZ a b : ℝ) • cR c = (detZ c b : ℝ) • cR a + (detZ a c : ℝ) • cR b := by
    refine Prod.ext ?_ ?_ <;> simp [cR, castR, toQ, detZ] <;> ring
  unfold lK
  rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← tl_smul, ← tl_smul, ← tl_smul, ← tl_add, hv]

lemma S_field {F : Type*} [Field F] {Sab Sac Scb R la lb lc pa pc pmc pmb Dab Dac Dcb β : F}
    (hla : la ≠ 0) (hlb : lb ≠ 0) (hlc : lc ≠ 0) (hS : Sab = Sac + Scb - R)
    (hβ : β = R + 1 / lc) (hp : pc + pmc = 1) (hD : Dab * lc = Dcb * la + Dac * lb) :
    Sab + pa / la + pmb / lb - Dab / (la * lb) =
      (Sac + pa / la + pmc / lc - Dac / (la * lc)) +
        (Scb + pc / lc + pmb / lb - Dcb / (lc * lb)) - β := by
  obtain rfl : pmc = 1 - pc := by linear_combination hp
  obtain rfl : Dab = (Dcb * la + Dac * lb) / lc := by field_simp; linear_combination hD
  subst hS hβ
  field_simp
  ring

lemma H_field {F : Type*} [Field F] {Suv Svu R lu lv lmu pu pv pmv D β : F}
    (hlu : lu ≠ 0) (hlv : lv ≠ 0) (hS : Suv + Svu = R) (hβ : β = R + 1 / lv)
    (hp : pv + pmv = 1) (hl : lmu = -lu) :
    (Suv + pu / lu + pmv / lv - D / (lu * lv)) + (Svu + pv / lv + pu / lmu - D / (lv * lmu)) =
      β := by
  obtain rfl : pmv = 1 - pv := by linear_combination hp
  subst hl hβ
  rw [← hS]
  field_simp
  ring

/-- **(S)**: for a primitive `c` inside `cone(a, b)`, `μ(a,b) = μ(a,c) + μ(c,b) - B₀(⟨ξ,c⟩)`. -/
theorem muK_subdiv {a b c : Lat} (hc : Int.gcd c.1 c.2 = 1) (hab : 0 < detZ a b)
    (hac : 0 < detZ a c) (hcb : 0 < detZ c b) :
    muK cm a b = muK cm a c + muK cm c b - algebraMap PS KK (betaS c) := by
  have hc0 := (ne_zero_of_detZ_pos hac).2
  unfold muK
  exact S_field (lK_ne_zero (ne_zero_of_detZ_pos hab).1) (lK_ne_zero (ne_zero_of_detZ_pos hab).2)
    (lK_ne_zero hc0) (SK_subdiv hc hab hac hcb) (betaS_KK hc0)
    (by rw [← map_add, phiS_pair cm hc0, map_one]) (lK_cramer a b c)

/-- **(H)**: for primitive `v` with `det(u,v) > 0`, `μ(u,v) + μ(v,-u) = B₀(⟨ξ,v⟩)`. -/
theorem muK_halfPlane {u v : Lat} (hv : Int.gcd v.1 v.2 = 1) (huv : 0 < detZ u v) :
    muK cm u v + muK cm v (-u) = algebraMap PS KK (betaS v) := by
  obtain ⟨hu, hv0⟩ := ne_zero_of_detZ_pos huv
  have hvu : detZ v (-u) = detZ u v := by rw [detZ_neg_right, detZ_swap, neg_neg]
  unfold muK
  rw [neg_neg, hvu]
  exact H_field (lK_ne_zero hu) (lK_ne_zero hv0) (SK_halfPlane hv huv) (betaS_KK hv0)
    (by rw [← map_add, phiS_pair cm hv0, map_one]) (lK_neg u)

/-! ## The function `G` and the four-case lemma -/

/-- `G(u) = μ(cone(u,d))` if `det(u,d) > 0`, and `B₀(⟨ξ,d⟩) - μ(cone(d,u))` otherwise. -/
def Gf (d u : Lat) : KK :=
  if 0 < detZ u d then muK cm u d else algebraMap PS KK (betaS d) - muK cm d u

/-- `G(-u) = G(u)`, from the half-plane identity. -/
lemma Gf_neg {d u : Lat} (hd : Int.gcd d.1 d.2 = 1) (hud : detZ u d ≠ 0) :
    Gf cm d (-u) = Gf cm d u := by
  unfold Gf
  rw [detZ_neg_left]
  rcases lt_or_gt_of_ne hud with h | h
  · rw [if_pos (show 0 < -detZ u d by omega), if_neg (show ¬ 0 < detZ u d by omega)]
    have := muK_halfPlane cm hd (show 0 < detZ (-u) d by rw [detZ_neg_left]; omega)
    rw [neg_neg] at this
    linear_combination this
  · rw [if_neg (show ¬ 0 < -detZ u d by omega), if_pos h]
    linear_combination -(muK_halfPlane cm hd h)

/-- The correction term of the four-case lemma. -/
def kap (d a b : Lat) : KK :=
  (if detZ a d < 0 then algebraMap PS KK (betaS a) else 0) +
    (if 0 < detZ b d then algebraMap PS KK (betaS b) else 0) -
    (if detZ a d < 0 ∧ 0 < detZ b d then 1 else 0)

/-- **Four-case lemma**: `μ(cone(a,b)) = G(a) - G(b) + κ(a,b)`. -/
theorem four_case {d a b : Lat} (hd : Int.gcd d.1 d.2 = 1) (ha : Int.gcd a.1 a.2 = 1)
    (hb : Int.gcd b.1 b.2 = 1) (hab : 0 < detZ a b) (had : detZ a d ≠ 0) (hbd : detZ b d ≠ 0) :
    muK cm a b = Gf cm d a - Gf cm d b + kap d a b := by
  unfold Gf kap
  rcases lt_or_gt_of_ne had with ha' | ha' <;> rcases lt_or_gt_of_ne hbd with hb' | hb'
  · -- `a` inside `cone(d, b)`
    have h1 : ¬ 0 < detZ a d := by omega
    have h2 : ¬ 0 < detZ b d := by omega
    simp only [h1, h2, ha', and_false, ↓reduceIte]
    have := muK_subdiv cm ha (show 0 < detZ d b by rw [detZ_swap]; omega)
      (show 0 < detZ d a by rw [detZ_swap]; omega) hab
    linear_combination -this
  · -- `-d` inside `cone(a, b)`
    have h1 : ¬ 0 < detZ a d := by omega
    simp only [h1, hb', ha', and_self, ↓reduceIte]
    have hS := muK_subdiv cm (gcd_neg hd) hab (show 0 < detZ a (-d) by rw [detZ_neg_right]; omega)
      (show 0 < detZ (-d) b by rw [detZ_neg_left, detZ_swap]; omega)
    have hH1 := muK_halfPlane cm ha (show 0 < detZ d a by rw [detZ_swap]; omega)
    have hH2 := muK_halfPlane cm hb (show 0 < detZ (-d) b by rw [detZ_neg_left, detZ_swap]; omega)
    rw [neg_neg] at hH2
    have hP : algebraMap PS KK (betaS d) + algebraMap PS KK (betaS (-d)) = 1 := by
      rw [← map_add, betaS_pair (by rintro rfl; simp at hd), map_one]
    linear_combination hS + hH1 + hH2 - hP
  · -- `d` inside `cone(a, b)`
    have h1 : ¬ detZ a d < 0 := by omega
    have h2 : ¬ 0 < detZ b d := by omega
    simp only [h1, h2, ha', false_and, ↓reduceIte]
    have := muK_subdiv cm hd hab ha' (show 0 < detZ d b by rw [detZ_swap]; omega)
    linear_combination this
  · -- `b` inside `cone(a, d)`
    have h1 : ¬ detZ a d < 0 := by omega
    simp only [h1, hb', ha', false_and, ↓reduceIte]
    have := muK_subdiv cm hb ha' hab hb'
    linear_combination -this

/-! ## Lattice polygons -/

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℚ n)

/-- All vertices are lattice points. -/
def IsLattice : Prop := ∀ i, ∃ w : Lat, P.v i = toQ w

variable {P}

lemma tau_eq_zero (hP : P.IsLattice) (j : ZMod n) : P.tau j = 0 := by
  obtain ⟨w, hw⟩ := hP j
  simp [tau, sv, hw, det_toQ]

lemma muEG_eq (hP : P.IsLattice) (j : ZMod n) : P.muEG cm j = phiS cm (P.pu j) := by
  unfold muEG muE phiS
  rw [P.tau_eq_zero hP j]
  obtain ⟨s, hs, h⟩ := cm.line_invariant (P.e j) (P.rq j) (P.e_ne_zero j) (P.rq_pos j).ne'
  rw [P.toQ_pu_eq, h, castR_smul, hl_smul_right _ _ (by exact_mod_cast hs)]
  rfl

/-- At a lattice vertex `vᵢ = w`, the primitive box is the box at the origin translated by `w`. -/
lemma sum_boxL_eq {i : ZMod n} {w : Lat} (hw : P.v i = toQ w) :
    ∑ x ∈ P.boxL i, E (cR x) = E (cR w) * ∑ y ∈ boxZ (P.va i) (P.vb i), E (cR y) := by
  have hset : P.boxL i = (boxZ (P.va i) (P.vb i)).map (Equiv.addRight w).toEmbedding := by
    ext x
    rw [Finset.mem_map_equiv, P.mem_boxL, mem_boxZ]
    simp only [Equiv.addRight_symm, Equiv.coe_addRight, ← sub_eq_add_neg]
    have hFa : P.Fa i x = (detZ (P.va i) (x - w) : ℚ) := by
      rw [P.Fa_eq, hw, ← toQ_sub, det_toQ]
    have hFb : P.Fb i x = (detZ (x - w) (P.vb i) : ℚ) := by
      rw [P.Fb_eq, hw, ← toQ_sub, det_toQ]
      congr 1
      simp only [vb, detZ, Prod.fst_neg, Prod.snd_neg]; ring
    rw [hFa, hFb]
    have hD : ((P.Dz i : ℤ) : ℚ) = ((detZ (P.va i) (P.vb i) : ℤ) : ℚ) := rfl
    rw [hD]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by exact_mod_cast h3, by exact_mod_cast h4⟩,
        by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨by exact_mod_cast h3, by exact_mod_cast h4⟩,
        by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hset, Finset.sum_map, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]
  rw [cR_add, E_add, mul_comm]

lemma bridge_field {F : Type*} [Field F] {e N den m C ta tb pa pb : F} (he : e ≠ 0)
    (h : e * N / den = e * m + C * e / (ta * tb) - e * pa / ta - e * pb / tb) :
    m = N / den + pa / ta + pb / tb - C / (ta * tb) := by
  have h2 : e * m = e * (N / den + pa / ta + pb / tb - C / (ta * tb)) := by
    linear_combination -h
  exact mul_left_cancel₀ he h2

/-- **The bridge**: at a lattice vertex, `μ_{vᵢ} = μ(Tᵢ)` for the tangent cone moved to the
origin, `Tᵢ = cone(uᵢ, -uᵢ₋₁)`. -/
theorem muV_eq_muK (hP : P.IsLattice) (i : ZMod n) :
    algebraMap PS KK (P.muV cm i) = muK cm (P.va i) (P.vb i) := by
  obtain ⟨w, hw⟩ := hP i
  have h := P.vertex_KK cm i
  have hv : P.toReal.v i = cR w := by rw [toReal_v, hw]; rfl
  have hpu : P.pu (i - 1) = -P.vb i := by rw [vb, neg_neg]
  rw [P.toFinset_indL, P.sum_boxL_eq hw, hv, P.muEG_eq cm hP i, P.muEG_eq cm hP (i - 1), hpu] at h
  simp only [map_mul] at h
  have hE : algebraMap PS KK (E (cR w)) ≠ 0 := by
    refine algebraMap_ne_zero' fun h0 => ?_
    have := E_mul_E_neg (cR w)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  unfold muK SK
  simp only [map_mul]
  exact bridge_field hE h

/-! ## Counting sign changes -/

/-- A primitive direction `d = (1, M)` not parallel to any edge. -/
lemma exists_dir : ∃ d : Lat, Int.gcd d.1 d.2 = 1 ∧ ∀ i, detZ (P.pu i) d ≠ 0 := by
  set M : ℤ := 1 + ∑ j, |(P.pu j).2|
  have hS : 0 ≤ ∑ j, |(P.pu j).2| := sum_nonneg fun j _ => abs_nonneg _
  refine ⟨(1, M), by simp, fun i h => ?_⟩
  simp only [detZ, mul_one] at h
  have hle : |(P.pu i).2| ≤ ∑ j, |(P.pu j).2| :=
    single_le_sum (f := fun j => |(P.pu j).2|) (fun j _ => abs_nonneg _) (mem_univ i)
  by_cases h1 : (P.pu i).1 = 0
  · rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
    exact P.pu_ne_zero i (Prod.ext h1 h)
  · have h2 : (P.pu i).2 = (P.pu i).1 * M := by linarith
    have h3 : |(P.pu i).2| = |(P.pu i).1| * M := by
      rw [h2, abs_mul, abs_of_pos (show 0 < M by omega)]
    have h4 : 1 ≤ |(P.pu i).1| := Int.one_le_abs h1
    nlinarith

lemma det_smul_left' (a b : ℚ × ℚ) (t : ℚ) : det (t • a) b = t * det a b := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- In direction `d`, the sign of `det(uᵢ, d)` changes from `+` to `-` exactly once. -/
theorem switch_count {d : Lat} (hnd : ∀ i, detZ (P.pu i) d ≠ 0) :
    ∑ i, (if detZ (P.pu i) d < 0 ∧ ¬ detZ (P.pu (i - 1)) d < 0 then (1 : KK) else 0) = 1 := by
  set m : ZMod n → ℚ := fun i => det (P.e i) (toQ d) with hm_def
  have hm : ∀ i, ((detZ (P.pu i) d : ℤ) : ℚ) = P.rq i * m i := fun i => by
    rw [← det_toQ, P.toQ_pu_eq, det_smul_left']
  have hN : ∀ i, detZ (P.pu i) d < 0 ↔ m i < 0 := fun i => by
    have hr := P.rq_pos i
    constructor
    · intro h
      have : ((detZ (P.pu i) d : ℤ) : ℚ) < 0 := by exact_mod_cast h
      rw [hm] at this
      by_contra hc; push_neg at hc; nlinarith [mul_nonneg hr.le hc]
    · intro h
      have : P.rq i * m i < 0 := mul_neg_of_pos_of_neg hr h
      rw [← hm] at this; exact_mod_cast this
  have hm0 : ∀ i, m i ≠ 0 := fun i h => hnd i (by
    have := hm i; rw [h, mul_zero] at this; exact_mod_cast this)
  simp only [hN]
  -- `∑ mᵢ = det(∑ eᵢ, d) = 0`
  have hsum : ∑ i, m i = 0 := by
    have : ∀ i, m i = det (P.v (i + 1)) (toQ d) - det (P.v i) (toQ d) := fun i => by
      simp only [hm_def, Polygon.e, det]; simp; ring
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, sum_shift (fun i => det (P.v i) (toQ d)),
      sub_self]
  have hne : (univ : Finset (ZMod n)).Nonempty := univ_nonempty
  have h1 : ∃ k, m k < 0 := by
    by_contra H; push_neg at H
    have : 0 < ∑ i, m i := sum_pos (fun i _ => lt_of_le_of_ne (H i) (hm0 i).symm) hne
    linarith
  have h0 : ∃ k, ¬ m k < 0 := by
    by_contra H; push_neg at H
    have : 0 < ∑ i, -m i := sum_pos (fun i _ => neg_pos.mpr (H i)) hne
    rw [sum_neg_distrib] at this; linarith
  obtain ⟨j, hj, hj'⟩ := exists_switch (fun i => m i < 0) h0 h1
  -- a point far away in direction `-d`
  set c : ZMod n → ℚ := fun i => det (P.e i) (P.v 0 - P.v i)
  set R : ℚ := ∑ i, (|c i| / |m i| + 1)
  set x : ℚ × ℚ := P.v 0 - R • toQ d
  have hL : ∀ i, P.L i x = c i - R * m i := fun i => by
    simp only [L, x, c, m]
    rw [show P.v 0 - R • toQ d - P.v i = (P.v 0 - P.v i) - R • toQ d by abel, det_sub_right,
      det_smul_right]
  have hR : ∀ i, |c i| + |m i| ≤ R * |m i| := fun i => by
    have hmi : 0 < |m i| := abs_pos.mpr (hm0 i)
    have : |c i| / |m i| + 1 ≤ R :=
      single_le_sum (f := fun i => |c i| / |m i| + 1)
        (fun k _ => by positivity) (mem_univ i)
    calc |c i| + |m i| = (|c i| / |m i| + 1) * |m i| := by field_simp
      _ ≤ R * |m i| := mul_le_mul_of_nonneg_right this hmi.le
  have hpos : ∀ i, m i < 0 → 0 ≤ P.L i x := fun i hi => by
    rw [hL]
    have := hR i
    rw [abs_of_neg hi] at this
    linarith [neg_abs_le (c i)]
  have hneg : ∀ i, ¬ m i < 0 → P.L i x < 0 := fun i hi => by
    have hi' : 0 < m i := lt_of_le_of_ne (not_lt.mp hi) (hm0 i).symm
    rw [hL]
    have := hR i
    rw [abs_of_pos hi'] at this
    linarith [le_abs_self (c i)]
  rw [sum_eq_single j]
  · rw [if_pos ⟨hj, hj'⟩]
  · intro k _ hkj
    rw [if_neg]
    rintro ⟨hk, hk'⟩
    exact hkj (P.switch_unique (hpos k hk) (hneg _ hk') (hpos j hj) (hneg _ hj'))
  · intro h; exact absurd (mem_univ j) h

/-! ## `∑ᵥ μᵥ = 1` -/

/-- **The vertex functions of a convex lattice polygon sum to `1`**, for any complement map. -/
theorem sum_muV (hP : P.IsLattice) : ∑ i, P.muV cm i = 1 := by
  obtain ⟨d, hd, hnd⟩ := P.exists_dir
  apply IsFractionRing.injective PS KK
  rw [map_sum, map_one]
  simp only [P.muV_eq_muK cm hP]
  set N : ZMod n → Prop := fun i => detZ (P.pu i) d < 0
  have key : ∀ i, muK cm (P.va i) (P.vb i) =
      (Gf cm d (P.pu i) - Gf cm d (P.pu (i - 1))) +
        ((if N i then algebraMap PS KK (betaS (P.pu i)) else 0) -
          (if N i ∧ N (i - 1) then 1 else 0)) +
        (if N (i - 1) then algebraMap PS KK (betaS (-P.pu (i - 1))) else 0) := fun i => by
    have hbd : detZ (-P.pu (i - 1)) d ≠ 0 := by
      rw [detZ_neg_left]; exact neg_ne_zero.mpr (hnd _)
    show muK cm (P.pu i) (-P.pu (i - 1)) = _
    rw [four_case cm hd (P.pu_gcd i) (gcd_neg (P.pu_gcd (i - 1))) (P.Dz_pos i) (hnd i) hbd,
      Gf_neg cm hd (hnd _)]
    unfold kap
    simp only [detZ_neg_left, neg_pos, N]
    ring
  rw [sum_congr rfl fun i _ => key i, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
    ← sum_shift (fun i => Gf cm d (P.pu (i - 1))),
    ← sum_shift (fun i => if N (i - 1) then algebraMap PS KK (betaS (-P.pu (i - 1))) else 0)]
  simp only [add_sub_cancel_right, sub_self, zero_add]
  rw [← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (P.switch_count hnd)
  have hpair : algebraMap PS KK (betaS (P.pu i)) + algebraMap PS KK (betaS (-P.pu i)) = 1 := by
    rw [← map_add, betaS_pair (P.pu_ne_zero i), map_one]
  simp only [N]
  by_cases h1 : detZ (P.pu i) d < 0 <;> by_cases h2 : detZ (P.pu (i - 1)) d < 0 <;>
    simp only [h1, h2, and_self, and_true, and_false, not_true_eq_false,
      not_false_eq_true, ↓reduceIte] <;> first | ring1 | linear_combination hpair

end Polygon

/-! ## Pick's theorem -/

lemma pdi_pow_one (i : Fin 2) (k : ℕ) : (pdi i ^ k) (1 : A) = if k = 0 then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have : pdi i (1 : A) = 0 := by simp [pdi]
    rw [this, map_zero, if_neg (Nat.succ_ne_zero k)]

lemma pdL_one (α : Fin 2 →₀ ℕ) : pdL α (1 : A) = if α = 0 then 1 else 0 := by
  rw [pdL, Module.End.mul_apply, pdi_pow_one]
  by_cases h1 : α 1 = 0
  · rw [if_pos h1, pdi_pow_one]
    by_cases h0 : α 0 = 0
    · rw [if_pos h0, if_pos]
      ext j; fin_cases j <;> simp [h0, h1]
    · rw [if_neg h0, if_neg]; rintro rfl; exact h0 rfl
  · rw [if_neg h1, map_zero, if_neg]; rintro rfl; exact h1 rfl

/-- `D(F)` applied to the constant `1` is the constant term of `F`. -/
lemma Dop_one (F : PS) : Dop F 1 = MvPolynomial.C ((coeff 0 F).coeff 0) := by
  unfold Dop DopN
  rw [MvPolynomial.totalDegree_one, zero_add, range_one, sum_singleton, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, pdL_one, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [MvPolynomial.smul_eq_C_mul, mul_one]
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

lemma coeff_zero_Bser_zero : coeff 0 (Bser 0) = 1 / 2 := by
  rw [coeff_zero_Bser, sub_zero]

/-- The constant term of `μ_{eᵢ}` is `-b₁(τᵢ) = ½ - τᵢ`, whatever the complement map. -/
lemma Polygon.coeff_muEG_eq {n : ℕ} [NeZero n] (P : Polygon ℚ n) (cm : ComplementMap)
    (i : ZMod n) : (coeff 0 (P.muEG cm i)).coeff 0 = coeff 0 (Bser (P.tau i)) := by
  rw [Polygon.muEG, Polygon.muE, coeff_lscale, pow_zero, one_mul, MvPolynomial.coeff_C,
    if_pos rfl]

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℚ n)

/-- The sum of the corner terms of the local Euler–Maclaurin formula for `h = 1`:
`∑ᵢ (D(μ_{vᵢ}) 1)(vᵢ) = ∑ᵢ μ_{vᵢ}(0)`. -/
def cornerSum (cm : ComplementMap) : ℝ := ∑ i, (coeff 0 (P.muV cm i)).coeff 0

/-- For any rational polygon, the corner sum is determined by the other terms with `h = 1`:
`∑ᵢ μ_{vᵢ}(0) = #(P ∩ ℤ²) - Area(P) - ∑ᵢ ℓᵢ (½ - τᵢ)`. -/
theorem cornerSum_eq (cm : ComplementMap) :
    P.cornerSum cm = (P.latPts.card : ℝ) - (∫ _ in P.toReal.carrier, (1 : ℝ)) -
      ∑ i, P.len i * coeff 0 (Bser (P.tau i)) := by
  have h := P.local_EM cm 1
  simp only [map_one, Dop_one, MvPolynomial.eval_C, P.coeff_muEG_eq cm,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, sum_const, nsmul_eq_mul,
    mul_one] at h
  rw [cornerSum]
  linarith

/-- **The corner sum does not depend on the complement map** (any rational polygon). -/
theorem cornerSum_indep (cm cm' : ComplementMap) : P.cornerSum cm = P.cornerSum cm' := by
  rw [cornerSum_eq, cornerSum_eq]

variable {P}

/-- **For a lattice polygon the corner sum is `1`** (the constant term of `∑ᵢ μ_{vᵢ} = 1`). -/
theorem cornerSum_lattice (cm : ComplementMap) (hP : P.IsLattice) : P.cornerSum cm = 1 := by
  rw [cornerSum, ← MvPolynomial.coeff_sum, ← map_sum, P.sum_muV cm hP,
    coeff_zero_eq_constantCoeff, map_one, MvPolynomial.coeff_zero_one]

end Polygon

/-- The standard complement map (orthogonal complement for the Euclidean scalar product). -/
def stdCM : ComplementMap := ComplementMap.ofScalarProduct
  ⟨1, 0, 1, fun u hu => by
    rcases u with ⟨x, y⟩
    have : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h; push_neg at h; exact hu (by simp [h.1, h.2])
    rcases this with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]⟩

namespace Polygon

variable {n : ℕ} [NeZero n] {P : Polygon ℚ n}

/-- **Pick's theorem**, extracted from the local Euler–Maclaurin formula for an *arbitrary*
complement map `cm`: the constant terms are `½` on every edge and sum to `1` over the vertices,
whatever `cm` is. -/
theorem pick_of_cm (cm : ComplementMap) (hP : P.IsLattice) :
    (P.latPts.card : ℝ) = (∫ _ in P.toReal.carrier, (1 : ℝ)) + (1 / 2) * ∑ i, P.len i + 1 := by
  have h := P.cornerSum_eq cm
  rw [cornerSum_lattice cm hP] at h
  simp only [P.tau_eq_zero hP, coeff_zero_Bser_zero] at h
  rw [Finset.mul_sum]
  linarith [show ∑ i, P.len i * (1 / 2 : ℝ) = ∑ i, 1 / 2 * P.len i from
    sum_congr rfl fun i _ => mul_comm _ _]

/-- **Pick's theorem** for convex lattice polygons:
`#(P ∩ ℤ²) = Area(P) + ½ ∑ᵢ ℓᵢ + 1`, with `ℓᵢ` the lattice length of the edge `eᵢ`. -/
theorem pick (hP : P.IsLattice) :
    (P.latPts.card : ℝ) = (∫ _ in P.toReal.carrier, (1 : ℝ)) + (1 / 2) * ∑ i, P.len i + 1 :=
  pick_of_cm stdCM hP

end Polygon

end Brion2D
