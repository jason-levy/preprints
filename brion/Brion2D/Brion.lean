import Brion2D.Polygon
import Brion2D.GenFun

/-!
# Brion's theorem for rational polygons

Let `P` be a convex polygon in `ℚ²` with rational vertices `v i`, and let `Cᵢ` be its tangent
cone at `v i`. Writing `S(X) = ∑_{x ∈ X ∩ ℤ²} z^x` (as a rational function, see `genFun`), we
prove

`S(P) = ∑ᵢ S(Cᵢ)`   (`Polygon.brion`)

in the field `ℚ(z₁, z₂)`. We also give the explicit form
`S(Cᵢ) = (∑_{x ∈ Πᵢ ∩ ℤ²} z^x) / ((1 - z^{pᵢ}) (1 - z^{qᵢ}))` where `pᵢ, qᵢ ∈ ℤ²` are integer
vectors along the two edges of `Cᵢ` and `Πᵢ = v i + [0,1) pᵢ + [0,1) qᵢ` is the half-open
parallelogram they span (`Polygon.genFun_cone`), and the resulting fully explicit identity
`Polygon.brion_explicit`.
-/

open Finset

noncomputable section

namespace Brion2D

/-! ## Lattice points -/

/-- The inclusion `ℤ² → ℚ²`. -/
def toQ (x : Lat) : ℚ × ℚ := ((x.1 : ℚ), (x.2 : ℚ))

@[simp] lemma toQ_fst (x : Lat) : (toQ x).1 = x.1 := rfl
@[simp] lemma toQ_snd (x : Lat) : (toQ x).2 = x.2 := rfl

lemma toQ_sub (x y : Lat) : toQ (x - y) = toQ x - toQ y := by
  refine Prod.ext ?_ ?_ <;> simp

lemma toQ_neg (x : Lat) : toQ (-x) = -toQ x := by
  refine Prod.ext ?_ ?_ <;> simp

lemma toQ_zero : toQ 0 = 0 := by
  refine Prod.ext ?_ ?_ <;> simp

/-- The lattice indicator function `x ↦ [x ∈ s]` on `ℤ²` of a subset `s ⊆ ℚ²`. -/
def ind (s : Set (ℚ × ℚ)) : Lat → ℚ := fun x => chi s (toQ x)

lemma support_ind_subset (s : Set (ℚ × ℚ)) :
    Function.support (ind s) ⊆ {x | toQ x ∈ s} := by
  intro x hx
  by_contra h
  exact hx (chi_of_not_mem h)

/-- A positive integer multiple of a rational vector, which lies in `ℤ²`. -/
def intDir (e : ℚ × ℚ) : Lat := (e.1.num * e.2.den, e.2.num * e.1.den)

/-- The scaling factor with `toQ (intDir e) = scal e • e`. -/
def scal (e : ℚ × ℚ) : ℚ := (e.1.den : ℚ) * e.2.den

lemma scal_pos (e : ℚ × ℚ) : 0 < scal e := by unfold scal; positivity

lemma toQ_intDir (e : ℚ × ℚ) : toQ (intDir e) = scal e • e := by
  have h1 := Rat.mul_den_eq_num e.1
  have h2 := Rat.mul_den_eq_num e.2
  refine Prod.ext ?_ ?_
  · simp only [toQ, intDir, scal, Prod.smul_fst, smul_eq_mul]
    push_cast
    rw [← h1]; ring
  · simp only [toQ, intDir, scal, Prod.smul_snd, smul_eq_mul]
    push_cast
    rw [← h2]; ring

lemma intDir_ne_zero {e : ℚ × ℚ} (he : e ≠ 0) : intDir e ≠ 0 := by
  intro h
  have := toQ_intDir e
  rw [h, toQ_zero] at this
  exact he ((smul_eq_zero.mp this.symm).resolve_left (scal_pos e).ne')

/-! ## Finiteness -/

lemma finite_of_bounded {S : Set Lat} (R : ℚ)
    (h : ∀ x ∈ S, |(x.1 : ℚ)| ≤ R ∧ |(x.2 : ℚ)| ≤ R) : S.Finite := by
  apply ((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).subset
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  rw [abs_le] at h1 h2
  have c := Int.le_ceil R
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : ((-⌈R⌉ : ℤ) : ℚ) ≤ (x.1 : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · have : (x.1 : ℚ) ≤ ((⌈R⌉ : ℤ) : ℚ) := by linarith
    exact_mod_cast this
  · have : ((-⌈R⌉ : ℤ) : ℚ) ≤ (x.2 : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · have : (x.2 : ℚ) ≤ ((⌈R⌉ : ℤ) : ℚ) := by linarith
    exact_mod_cast this

/-- Lattice points in a bounded parallelogram-shaped region are finite in number. -/
lemma finite_strip (a b s : ℚ × ℚ) (hab : det a b ≠ 0) (M : ℚ) :
    {x : Lat | |det a (toQ x - s)| ≤ M ∧ |det b (toQ x - s)| ≤ M}.Finite := by
  have hD : 0 < |det a b| := abs_pos.mpr hab
  apply finite_of_bounded
    (M * (|a.1| + |b.1| + |a.2| + |b.2|) / |det a b| + |s.1| + |s.2|)
  rintro x ⟨h1, h2⟩
  set w := toQ x - s with hw
  have hM : 0 ≤ M := le_trans (abs_nonneg _) h1
  have hw1 : det a b * w.1 = -det b w * a.1 + det a w * b.1 := by det_simp; ring
  have hw2 : det a b * w.2 = -det b w * a.2 + det a w * b.2 := by det_simp; ring
  have b1 : |det a b| * |w.1| ≤ M * (|a.1| + |b.1|) := by
    calc |det a b| * |w.1| = |det a b * w.1| := (abs_mul _ _).symm
      _ = |-det b w * a.1 + det a w * b.1| := by rw [hw1]
      _ ≤ |-det b w * a.1| + |det a w * b.1| := abs_add_le _ _
      _ = |det b w| * |a.1| + |det a w| * |b.1| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ M * |a.1| + M * |b.1| := by gcongr
      _ = M * (|a.1| + |b.1|) := by ring
  have b2 : |det a b| * |w.2| ≤ M * (|a.2| + |b.2|) := by
    calc |det a b| * |w.2| = |det a b * w.2| := (abs_mul _ _).symm
      _ = |-det b w * a.2 + det a w * b.2| := by rw [hw2]
      _ ≤ |-det b w * a.2| + |det a w * b.2| := abs_add_le _ _
      _ = |det b w| * |a.2| + |det a w| * |b.2| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ M * |a.2| + M * |b.2| := by gcongr
      _ = M * (|a.2| + |b.2|) := by ring
  have c1 : |w.1| ≤ M * (|a.1| + |b.1| + |a.2| + |b.2|) / |det a b| := by
    rw [le_div_iff₀ hD]
    nlinarith [abs_nonneg a.2, abs_nonneg b.2]
  have c2 : |w.2| ≤ M * (|a.1| + |b.1| + |a.2| + |b.2|) / |det a b| := by
    rw [le_div_iff₀ hD]
    nlinarith [abs_nonneg a.1, abs_nonneg b.1]
  have e1 : (x.1 : ℚ) = w.1 + s.1 := by simp [hw]
  have e2 : (x.2 : ℚ) = w.2 + s.2 := by simp [hw]
  constructor
  · rw [e1]
    linarith [abs_add_le w.1 s.1, abs_nonneg s.2]
  · rw [e2]
    linarith [abs_add_le w.2 s.2, abs_nonneg s.1]

/-! ## Difference operators on products of half-plane indicators -/

/-- If `α` decreases by `c₁` under translation by `q` and is `p`-invariant, while `β` is
`q`-invariant and decreases by `c₂` under translation by `p`, then applying `1 - z^p` and
`1 - z^q` to the indicator of `{α ≥ 0, β ≥ 0}` gives the indicator of the half-open box
`{0 ≤ α < c₁, 0 ≤ β < c₂}`. -/
lemma diff_diff_quadrant {α β : Lat → ℚ} {p q : Lat} {c₁ c₂ : ℚ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hαq : ∀ x, α (x - q) = α x - c₁) (hβq : ∀ x, β (x - q) = β x)
    (hαp : ∀ x, α (x - p) = α x) (hβp : ∀ x, β (x - p) = β x - c₂)
    (f g : Lat → ℚ) (hf : ∀ x, f x = if 0 ≤ α x ∧ 0 ≤ β x then 1 else 0)
    (hg : ∀ x, g x = if (0 ≤ α x ∧ α x < c₁) ∧ (0 ≤ β x ∧ β x < c₂) then 1 else 0) :
    diff p (diff q f) = g := by
  have hI : ∀ a c : ℚ, 0 < c → (if 0 ≤ a then (1 : ℚ) else 0) - (if 0 ≤ a - c then 1 else 0) =
      (if 0 ≤ a then 1 else 0) * (if a < c then 1 else 0) := by
    intro a c hc
    by_cases h1 : 0 ≤ a
    · by_cases h2 : 0 ≤ a - c
      · rw [if_pos h1, if_pos h2, if_neg (by linarith)]; norm_num
      · rw [if_pos h1, if_neg h2, if_pos (by linarith)]; norm_num
    · rw [if_neg h1, if_neg (by linarith)]; norm_num
  have hM : ∀ (A B : Prop) [Decidable A] [Decidable B],
      (if A ∧ B then (1 : ℚ) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
    intro A B _ _
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  funext x
  simp only [diff, hf, hg]
  rw [hαq (x - p), hβq (x - p), hαp, hβp, hαq, hβq]
  generalize α x = a
  generalize β x = b
  simp only [hM]
  calc _ = ((if 0 ≤ a then (1 : ℚ) else 0) - (if 0 ≤ a - c₁ then 1 else 0)) *
        ((if 0 ≤ b then (1 : ℚ) else 0) - (if 0 ≤ b - c₂ then 1 else 0)) := by ring
    _ = _ := by rw [hI a c₁ hc₁, hI b c₂ hc₂]

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon n)

lemma L_sub_smul (i : ZMod n) (y w : ℚ × ℚ) (t : ℚ) :
    P.L i (y - t • w) = P.L i y - t * det (P.e i) w := by
  unfold L; det_simp; ring

/-! ## The polygon has finitely many lattice points -/

lemma finSupp_ind_carrier : FinSupp (ind P.carrier) := by
  apply ((finite_strip (P.e (0 - 1)) (P.e 0) (P.v 0) (P.det_e_pos 0).ne' P.area2)).subset
  refine (support_ind_subset _).trans ?_
  intro x hx
  have h1 := hx (0 - 1)
  have h2 := hx 0
  have h1' := P.L_le_area2 hx (0 - 1)
  have h2' := P.L_le_area2 hx 0
  rw [P.L_pred] at h1 h1'
  change 0 ≤ det (P.e 0) (toQ x - P.v 0) at h2
  change det (P.e 0) (toQ x - P.v 0) ≤ P.area2 at h2'
  exact ⟨abs_le.mpr ⟨by linarith [P.area2_pos], h1'⟩, abs_le.mpr ⟨by linarith [P.area2_pos], h2'⟩⟩

/-- The generating function of the polygon is the Laurent polynomial `∑_{x ∈ P ∩ ℤ²} z^x`. -/
lemma genFun_carrier :
    genFun (ind P.carrier) = algebraMap LP K (toLP (ind P.carrier) P.finSupp_ind_carrier) :=
  genFun_of_finSupp _

/-! ## Half-planes and the plane contribute nothing -/

lemma diff_ind_halfPlane (i : ZMod n) : diff (intDir (P.e i)) (ind (P.halfPlane i)) = 0 := by
  funext x
  have h : toQ (x - intDir (P.e i)) ∈ P.halfPlane i ↔ toQ x ∈ P.halfPlane i := by
    rw [toQ_sub, toQ_intDir]
    simp only [halfPlane, Set.mem_setOf_eq, L_sub_smul, det_self, mul_zero, sub_zero]
  simp only [diff, ind, Pi.zero_apply]
  by_cases hx : toQ x ∈ P.halfPlane i
  · rw [chi_of_mem hx, chi_of_mem (h.mpr hx), sub_self]
  · rw [chi_of_not_mem hx, chi_of_not_mem (fun h' => hx (h.mp h')), sub_self]

lemma genFun_halfPlane (i : ZMod n) : genFun (ind (P.halfPlane i)) = 0 :=
  genFun_eq_zero_of_invariant (intDir_ne_zero (P.e_ne_zero i)) (P.diff_ind_halfPlane i)

lemma admissible_halfPlane (i : ZMod n) : Admissible (ind (P.halfPlane i)) :=
  .of_invariant (intDir_ne_zero (P.e_ne_zero i)) (P.diff_ind_halfPlane i)

lemma diff_one : diff ((1, 0) : Lat) (fun _ => (1 : ℚ)) = 0 := by
  funext x; simp [diff]

lemma one_ne_zero_lat : ((1, 0) : Lat) ≠ 0 := by simp

/-! ## Tangent cones -/

/-- Integer vector along the edge from `v i` to `v (i-1)`. -/
def p (i : ZMod n) : Lat := -intDir (P.e (i - 1))

/-- Integer vector along the edge from `v i` to `v (i+1)`. -/
def q (i : ZMod n) : Lat := intDir (P.e i)

lemma p_ne_zero (i : ZMod n) : P.p i ≠ 0 :=
  neg_ne_zero.mpr (intDir_ne_zero (P.e_ne_zero _))

lemma q_ne_zero (i : ZMod n) : P.q i ≠ 0 := intDir_ne_zero (P.e_ne_zero _)

/-- `c₁ = det(e_{i-1}, q)`: the width of the fundamental box in the `L_{i-1}` direction. -/
def c₁ (i : ZMod n) : ℚ := scal (P.e i) * det (P.e (i - 1)) (P.e i)

/-- `c₂ = det(e_i, p)`: the width of the fundamental box in the `L_i` direction. -/
def c₂ (i : ZMod n) : ℚ := scal (P.e (i - 1)) * det (P.e (i - 1)) (P.e i)

lemma c₁_pos (i : ZMod n) : 0 < P.c₁ i := mul_pos (scal_pos _) (P.det_e_pos i)
lemma c₂_pos (i : ZMod n) : 0 < P.c₂ i := mul_pos (scal_pos _) (P.det_e_pos i)

/-- The half-open fundamental parallelogram `v i + [0,1) p + [0,1) q` of the cone at `v i`,
described by the two edge functionals. -/
def box (i : ZMod n) : Set (ℚ × ℚ) :=
  {y | (0 ≤ P.L (i - 1) y ∧ P.L (i - 1) y < P.c₁ i) ∧ (0 ≤ P.L i y ∧ P.L i y < P.c₂ i)}

lemma toQ_sub_p (i : ZMod n) (x : Lat) :
    toQ (x - P.p i) = toQ x - (-scal (P.e (i - 1))) • P.e (i - 1) := by
  rw [toQ_sub, p, toQ_neg, toQ_intDir, neg_smul]

lemma toQ_sub_q (i : ZMod n) (x : Lat) :
    toQ (x - P.q i) = toQ x - scal (P.e i) • P.e i := by
  rw [toQ_sub, q, toQ_intDir]

/-- The box really is the half-open parallelogram `v i + [0,1) pᵢ + [0,1) qᵢ`. -/
theorem mem_box_iff (i : ZMod n) (y : ℚ × ℚ) :
    y ∈ P.box i ↔ ∃ t₁ t₂ : ℚ, (0 ≤ t₁ ∧ t₁ < 1) ∧ (0 ≤ t₂ ∧ t₂ < 1) ∧
      y = P.v i + t₁ • toQ (P.p i) + t₂ • toQ (P.q i) := by
  have hp : toQ (P.p i) = (-scal (P.e (i - 1))) • P.e (i - 1) := by
    rw [p, toQ_neg, toQ_intDir, neg_smul]
  have hq : toQ (P.q i) = scal (P.e i) • P.e i := by rw [q, toQ_intDir]
  have hD := P.det_e_pos i
  have hs1 := scal_pos (P.e (i - 1))
  have hs2 := scal_pos (P.e i)
  -- the two edge functionals in the coordinates `t₁, t₂`
  have key : ∀ t₁ t₂ : ℚ, P.L (i - 1) (P.v i + t₁ • toQ (P.p i) + t₂ • toQ (P.q i)) =
      t₂ * P.c₁ i ∧ P.L i (P.v i + t₁ • toQ (P.p i) + t₂ • toQ (P.q i)) = t₁ * P.c₂ i := by
    intro t₁ t₂
    rw [P.L_pred, L, hp, hq, c₁, c₂]
    constructor <;> (det_simp; ring)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨P.L i y / P.c₂ i, P.L (i - 1) y / P.c₁ i,
      ⟨div_nonneg h3 (P.c₂_pos i).le, (div_lt_one (P.c₂_pos i)).mpr h4⟩,
      ⟨div_nonneg h1 (P.c₁_pos i).le, (div_lt_one (P.c₁_pos i)).mpr h2⟩, ?_⟩
    rw [P.L_pred, L, hp, hq, c₁, c₂]
    have hD' : det (P.e (i - 1)) (P.e i) ≠ 0 := hD.ne'
    set a := P.e (i - 1)
    set b := P.e i
    refine Prod.ext ?_ ?_
    · det_simp
      have hD3 : -(b.1 * a.2) + b.2 * a.1 ≠ 0 := by intro h; apply hD'; linarith
      field_simp
      linear_combination (-(y.1 - (P.v i).1)) * mul_inv_cancel₀ hD3
    · det_simp
      have hD3 : -(b.1 * a.2) + b.2 * a.1 ≠ 0 := by intro h; apply hD'; linarith
      field_simp
      linear_combination (-(y.2 - (P.v i).2)) * mul_inv_cancel₀ hD3
  · rintro ⟨t₁, t₂, ⟨h1, h2⟩, ⟨h3, h4⟩, rfl⟩
    obtain ⟨k1, k2⟩ := key t₁ t₂
    have c1 := P.c₁_pos i
    have c2 := P.c₂_pos i
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [k1]; positivity
    · rw [k1]; nlinarith
    · rw [k2]; positivity
    · rw [k2]; nlinarith

lemma diffs_ind_cone (i : ZMod n) :
    diffs [P.p i, P.q i] (ind (P.cone i)) = ind (P.box i) := by
  rw [diffs_cons, diffs_cons, diffs_nil]
  apply diff_diff_quadrant (α := fun x => P.L (i - 1) (toQ x)) (β := fun x => P.L i (toQ x))
    (P.c₁_pos i) (P.c₂_pos i)
  · intro x
    simp only [toQ_sub_q, L_sub_smul, c₁]
  · intro x
    simp only [toQ_sub_q, L_sub_smul, det_self, mul_zero, sub_zero]
  · intro x
    simp only [toQ_sub_p, L_sub_smul, det_self, mul_zero, sub_zero]
  · intro x
    simp only [toQ_sub_p, L_sub_smul, c₂]
    rw [det_swap]; ring
  · intro x
    by_cases h : toQ x ∈ P.cone i
    · rw [ind, chi_of_mem h, if_pos (show 0 ≤ P.L (i - 1) (toQ x) ∧ 0 ≤ P.L i (toQ x) from h)]
    · rw [ind, chi_of_not_mem h,
        if_neg (show ¬(0 ≤ P.L (i - 1) (toQ x) ∧ 0 ≤ P.L i (toQ x)) from h)]
  · intro x
    by_cases h : toQ x ∈ P.box i
    · rw [ind, chi_of_mem h, if_pos (show (0 ≤ P.L (i - 1) (toQ x) ∧ P.L (i - 1) (toQ x) < P.c₁ i)
        ∧ (0 ≤ P.L i (toQ x) ∧ P.L i (toQ x) < P.c₂ i) from h)]
    · rw [ind, chi_of_not_mem h, if_neg (show ¬((0 ≤ P.L (i - 1) (toQ x) ∧
        P.L (i - 1) (toQ x) < P.c₁ i) ∧ (0 ≤ P.L i (toQ x) ∧ P.L i (toQ x) < P.c₂ i)) from h)]

lemma finSupp_ind_box (i : ZMod n) : FinSupp (ind (P.box i)) := by
  apply (finite_strip (P.e (i - 1)) (P.e i) (P.v i) (P.det_e_pos i).ne'
    (P.c₁ i + P.c₂ i)).subset
  refine (support_ind_subset _).trans ?_
  rintro x ⟨⟨h1, h2⟩, h3, h4⟩
  rw [P.L_pred] at h1 h2
  change 0 ≤ det (P.e i) (toQ x - P.v i) at h3
  change det (P.e i) (toQ x - P.v i) < P.c₂ i at h4
  have := P.c₁_pos i
  have := P.c₂_pos i
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma admissible_cone (i : ZMod n) : Admissible (ind (P.cone i)) := by
  refine ⟨[P.p i, P.q i], ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [P.p_ne_zero i, P.q_ne_zero i]
  · rw [P.diffs_ind_cone i]; exact P.finSupp_ind_box i

/-- The generating function of the tangent cone at `v i`:
`S(Cᵢ) = (∑_{x ∈ Πᵢ ∩ ℤ²} z^x) / ((1 - z^{pᵢ}) (1 - z^{qᵢ}))`. -/
theorem genFun_cone (i : ZMod n) :
    genFun (ind (P.cone i)) =
      algebraMap LP K (toLP (ind (P.box i)) (P.finSupp_ind_box i)) /
        algebraMap LP K ((1 - zz (P.p i)) * (1 - zz (P.q i))) := by
  have hl : ∀ v ∈ [P.p i, P.q i], v ≠ 0 := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    exacts [P.p_ne_zero i, P.q_ne_zero i]
  have hf : FinSupp (diffs [P.p i, P.q i] (ind (P.cone i))) := by
    rw [P.diffs_ind_cone i]; exact P.finSupp_ind_box i
  rw [genFun_eq _ hl hf, toLP_congr (P.diffs_ind_cone i) hf (P.finSupp_ind_box i)]
  simp [den]

/-! ## Brion's theorem -/

lemma ind_carrier_eq :
    ind P.carrier =
      (∑ i, ind (P.cone i) - ∑ i, ind (P.halfPlane i)) + fun _ => (1 : ℚ) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  exact P.indicator_identity (toQ x)

/-- **Brion's theorem** for a rational polygon: the lattice-point generating function of `P` is
the sum of those of its tangent cones, as rational functions. -/
theorem brion : genFun (ind P.carrier) = ∑ i, genFun (ind (P.cone i)) := by
  have hC : Admissible (∑ i, ind (P.cone i)) :=
    admissible_sum _ _ fun i _ => P.admissible_cone i
  have hH : Admissible (∑ i, ind (P.halfPlane i)) :=
    admissible_sum _ _ fun i _ => P.admissible_halfPlane i
  have h1 : Admissible (fun _ : Lat => (1 : ℚ)) := .of_invariant one_ne_zero_lat diff_one
  have hCH : Admissible (∑ i, ind (P.cone i) - ∑ i, ind (P.halfPlane i)) := by
    rw [sub_eq_add_neg]; exact hC.add hH.neg
  rw [P.ind_carrier_eq, genFun_add hCH h1, genFun_sub hC hH,
    genFun_sum _ _ (fun i _ => P.admissible_cone i),
    genFun_sum _ _ (fun i _ => P.admissible_halfPlane i),
    genFun_eq_zero_of_invariant one_ne_zero_lat diff_one]
  simp [P.genFun_halfPlane]

/-- **Brion's theorem**, explicit form: in `ℚ(z₁, z₂)`,
`∑_{x ∈ P ∩ ℤ²} z^x = ∑ᵢ (∑_{x ∈ Πᵢ ∩ ℤ²} z^x) / ((1 - z^{pᵢ}) (1 - z^{qᵢ}))`. -/
theorem brion_explicit :
    algebraMap LP K (toLP (ind P.carrier) P.finSupp_ind_carrier) =
      ∑ i, algebraMap LP K (toLP (ind (P.box i)) (P.finSupp_ind_box i)) /
        algebraMap LP K ((1 - zz (P.p i)) * (1 - zz (P.q i))) := by
  rw [← P.genFun_carrier, P.brion]
  exact Finset.sum_congr rfl fun i _ => P.genFun_cone i

end Polygon

end Brion2D
