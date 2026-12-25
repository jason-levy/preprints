import Brion2D.Polygon
import Brion2D.GenFun

/-!
# Brion's theorem for rational polygons

Let `P` be a convex polygon in `ℚ²` with rational vertices `v i`, and let `Cᵢ` be its tangent
cone at `v i`. Writing `S(X) = ∑_{x ∈ X ∩ ℤ²} z^x` (as a rational function, see `genFun`), we
prove

`S(P) = ∑ᵢ S(Cᵢ)`   (`Polygon.brion`)

in the field `ℚ(z₁, z₂)`, and more generally for every lattice-sum valuation
(`Polygon.brion_val`), as an instance of the abstract `DiffVal.val_brion`.

This file also contains the integer lattice data used throughout: integer determinants,
primitive vectors `uᵢ` along the edges, the lattice points of the half-open fundamental
parallelogram `Πᵢ = vᵢ + [0,1) a + [0,1) b` of the tangent cone with primitive generators
`a = uᵢ`, `b = -u_{i-1}` (`boxL`), and the bijection of `Πᵢ ∩ ℤ²` with `det(a,b)` consecutive
integers (`box_sum`). With these, `S(Cᵢ) = (∑_{x ∈ Πᵢ ∩ ℤ²} z^x) / ((1 - z^b)(1 - z^a))`
(`Polygon.genFun_cone`), giving the fully explicit identity `Polygon.brion_explicit`.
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

/-! ## Integer determinants and primitive vectors -/

/-- The determinant of two lattice vectors. -/
def detZ (a b : Lat) : ℤ := a.1 * b.2 - a.2 * b.1

lemma det_toQ (a b : Lat) : det (toQ a) (toQ b) = (detZ a b : ℚ) := by
  simp [det, detZ, toQ]

lemma detZ_add_right (a b c : Lat) : detZ a (b + c) = detZ a b + detZ a c := by
  simp [detZ]; ring

lemma detZ_smul_right (a b : Lat) (k : ℤ) : detZ a (k • b) = k * detZ a b := by
  simp [detZ]; ring

lemma detZ_sub_right (a b c : Lat) : detZ a (b - c) = detZ a b - detZ a c := by
  simp [detZ]; ring

lemma detZ_self (a : Lat) : detZ a a = 0 := by simp [detZ]; ring

/-- The primitive integer vector positively proportional to a nonzero rational vector. -/
def prim (e : ℚ × ℚ) : Lat :=
  ((intDir e).1 / (Int.gcd (intDir e).1 (intDir e).2 : ℤ),
    (intDir e).2 / (Int.gcd (intDir e).1 (intDir e).2 : ℤ))

lemma gcd_intDir_pos {e : ℚ × ℚ} (he : e ≠ 0) : 0 < Int.gcd (intDir e).1 (intDir e).2 := by
  apply Int.gcd_pos_iff.mpr
  by_contra h
  push_neg at h
  exact intDir_ne_zero he (Prod.ext h.1 h.2)

lemma toQ_prim {e : ℚ × ℚ} (he : e ≠ 0) :
    toQ (prim e) = (scal e / Int.gcd (intDir e).1 (intDir e).2) • e := by
  have hg := gcd_intDir_pos he
  set g := Int.gcd (intDir e).1 (intDir e).2
  have h1 : ((intDir e).1 / (g : ℤ) : ℤ) * g = (intDir e).1 :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have h2 : ((intDir e).2 / (g : ℤ) : ℤ) * g = (intDir e).2 :=
    Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have hI := toQ_intDir e
  have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst hI
    simp only [toQ_fst, Prod.smul_fst, smul_eq_mul] at this ⊢
    rw [prim]
    simp only
    rw [div_mul_eq_mul_div, eq_div_iff hgQ, ← this]
    exact_mod_cast h1
  · have := congrArg Prod.snd hI
    simp only [toQ_snd, Prod.smul_snd, smul_eq_mul] at this ⊢
    rw [prim]
    simp only
    rw [div_mul_eq_mul_div, eq_div_iff hgQ, ← this]
    exact_mod_cast h2

lemma prim_scale_pos {e : ℚ × ℚ} (he : e ≠ 0) :
    0 < scal e / Int.gcd (intDir e).1 (intDir e).2 :=
  div_pos (scal_pos e) (by exact_mod_cast gcd_intDir_pos he)

lemma gcd_prim {e : ℚ × ℚ} (he : e ≠ 0) : Int.gcd (prim e).1 (prim e).2 = 1 :=
  Int.gcd_div_gcd_div_gcd (gcd_intDir_pos he)

/-- Bezout: a primitive vector `q` has `detZ q y = j` solvable for every `j`. -/
lemma detZ_surj {q : Lat} (hq : Int.gcd q.1 q.2 = 1) (j : ℤ) : ∃ y : Lat, detZ q y = j := by
  refine ⟨(-(j * Int.gcdB q.1 q.2), j * Int.gcdA q.1 q.2), ?_⟩
  have := Int.gcd_eq_gcd_ab q.1 q.2
  rw [hq] at this
  simp only [detZ]
  linear_combination (-j) * this

/-- The kernel of `detZ q` on `ℤ²` is `ℤ q` for primitive `q`. -/
lemma detZ_ker {q : Lat} (hq : Int.gcd q.1 q.2 = 1) {y : Lat} (hy : detZ q y = 0) :
    ∃ k : ℤ, y = k • q := by
  have hb := Int.gcd_eq_gcd_ab q.1 q.2
  rw [hq] at hb
  set A := Int.gcdA q.1 q.2
  set B := Int.gcdB q.1 q.2
  refine ⟨A * y.1 + B * y.2, Prod.ext ?_ ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    simp only [detZ] at hy
    linear_combination y.1 * hb - B * hy
  · simp only [Prod.smul_snd, smul_eq_mul]
    simp only [detZ] at hy
    linear_combination y.2 * hb + A * hy

/-! ## Lattice points of a fundamental parallelogram -/

/-- The lattice points of a half-open parallelogram project bijectively, under `detZ q` with `q`
primitive along one side, onto `D` consecutive integers. -/
theorem box_sum {M : Type*} [AddCommMonoid M] {q r : Lat} (hq : Int.gcd q.1 q.2 = 1)
    (hr : detZ q r = 0) (hrq : ∀ y, detZ q y = 0 → ∃ k : ℤ, y = k • r)
    (s : ℚ) (D : ℕ) (hD : 0 < D) (H : Lat → ℚ)
    (hH : ∀ x (k : ℤ), H (x + k • r) = H x + k * D)
    (Bx : Finset Lat)
    (hBx : ∀ x, x ∈ Bx ↔ (0 ≤ (detZ q x : ℚ) - s ∧ (detZ q x : ℚ) - s < D) ∧
      (0 ≤ H x ∧ H x < D))
    (g : ℚ → M) :
    ∑ x ∈ Bx, g ((detZ q x : ℚ) - s) = ∑ j ∈ range D, g (⌈s⌉ + j - s) := by
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  -- the integer index of a box point
  have idx : ∀ x ∈ Bx, ∃ j : ℕ, j < D ∧ detZ q x = ⌈s⌉ + j := by
    intro x hx
    rw [hBx] at hx
    obtain ⟨⟨h1, h2⟩, -⟩ := hx
    have c1 : ⌈s⌉ ≤ detZ q x := Int.ceil_le.mpr (by linarith)
    have c2 : detZ q x < ⌈s⌉ + D := by
      have : (detZ q x : ℚ) < s + D := by linarith
      have : ((detZ q x - D : ℤ) : ℚ) < s := by push_cast; linarith
      have := Int.lt_ceil.mpr this
      omega
    refine ⟨(detZ q x - ⌈s⌉).toNat, by omega, by omega⟩
  refine Finset.sum_nbij' (fun x => (detZ q x - ⌈s⌉).toNat) ?inv ?h1 ?h2 ?h3 ?h4 ?h5
  case inv =>
    -- inverse: choose a lattice point with the right `detZ` and shift it into the box
    intro j
    exact (Classical.choose (detZ_surj hq (⌈s⌉ + j))) +
      ⌈-H (Classical.choose (detZ_surj hq (⌈s⌉ + j))) / D⌉ • r
  · intro x hx
    obtain ⟨j, hj, hjx⟩ := idx x hx
    simp only [mem_range]
    omega
  · intro j hj
    simp only [mem_range] at hj
    set y := Classical.choose (detZ_surj hq (⌈s⌉ + j))
    have hy : detZ q y = ⌈s⌉ + j := Classical.choose_spec (detZ_surj hq (⌈s⌉ + j))
    set k := ⌈-H y / D⌉
    rw [hBx]
    have hdet : detZ q (y + k • r) = ⌈s⌉ + j := by
      rw [detZ_add_right, detZ_smul_right, hr, mul_zero, add_zero, hy]
    rw [hdet, hH]
    have hk1 : -H y / D ≤ k := Int.le_ceil _
    have hk2 : (k : ℚ) < -H y / D + 1 := Int.ceil_lt_add_one _
    have hk1' : -H y ≤ k * D := by rwa [div_le_iff₀ hDq] at hk1
    have hk2' : k * D < -H y + D := by
      have : (k : ℚ) < (-H y + D) / D := by rw [add_div, div_self hDq.ne']; exact hk2
      rwa [lt_div_iff₀ hDq] at this
    have hs1 := Int.le_ceil s
    have hs2 := Int.ceil_lt_add_one s
    have hjD : (j : ℚ) + 1 ≤ D := by exact_mod_cast hj
    push_cast
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro x hx
    obtain ⟨j, hj, hjx⟩ := idx x hx
    set y := Classical.choose (detZ_surj hq (⌈s⌉ + ((detZ q x - ⌈s⌉).toNat : ℤ)))
    have hy : detZ q y = ⌈s⌉ + ((detZ q x - ⌈s⌉).toNat : ℤ) :=
      Classical.choose_spec (detZ_surj hq _)
    have hyx : detZ q (y - x) = 0 := by
      rw [sub_eq_add_neg, detZ_add_right, show -x = (-1 : ℤ) • x by simp, detZ_smul_right, hy]
      omega
    obtain ⟨m, hm⟩ := hrq _ hyx
    have hxm : y = x + m • r := by rw [← hm]; abel
    rw [hxm, hH]
    rw [hBx] at hx
    obtain ⟨-, hx1, hx2⟩ := hx
    -- the shift `⌈-(H x + m D)/D⌉ = -m`
    have : ⌈-(H x + (m : ℚ) * D) / D⌉ = -m := by
      rw [Int.ceil_eq_iff]
      constructor
      · rw [lt_div_iff₀ hDq]; push_cast; nlinarith
      · rw [div_le_iff₀ hDq]; push_cast; nlinarith
    rw [this, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  · intro j hj
    simp only [mem_range] at hj
    have hy : detZ q (Classical.choose (detZ_surj hq (⌈s⌉ + j))) = ⌈s⌉ + j :=
      Classical.choose_spec (detZ_surj hq (⌈s⌉ + j))
    rw [detZ_add_right, detZ_smul_right, hr, mul_zero, add_zero, hy]
    omega
  · intro x hx
    obtain ⟨j, hj, hjx⟩ := idx x hx
    rw [hjx]
    congr 1
    have : ((⌈s⌉ + j - ⌈s⌉ : ℤ)).toNat = j := by omega
    rw [this]
    push_cast; ring

/-- Two difference operators along the edges `b`, `a` of a lattice cone
`{det(x, b) ≥ s₁, det(a, x) ≥ s₂}` (with `det(a,b) > 0`) turn its indicator into the indicator of
the half-open fundamental parallelogram at its apex. -/
lemma diffs_quadrant {a b : Lat} (hD : 0 < detZ a b) {s₁ s₂ : ℚ} {f g : Lat → ℚ}
    (hf : ∀ x, f x = if 0 ≤ (detZ x b : ℚ) - s₁ ∧ 0 ≤ (detZ a x : ℚ) - s₂ then 1 else 0)
    (hg : ∀ x, g x = if (0 ≤ (detZ x b : ℚ) - s₁ ∧ (detZ x b : ℚ) - s₁ < detZ a b) ∧
      (0 ≤ (detZ a x : ℚ) - s₂ ∧ (detZ a x : ℚ) - s₂ < detZ a b) then 1 else 0) :
    diffs [b, a] f = g := by
  rw [diffs_cons, diffs_cons, diffs_nil]
  have hD' : (0 : ℚ) < detZ a b := by exact_mod_cast hD
  apply diff_diff_quadrant (α := fun x => (detZ x b : ℚ) - s₁)
    (β := fun x => (detZ a x : ℚ) - s₂) hD' hD' _ _ _ _ f g hf hg <;>
  · intro x; simp only [detZ, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon ℚ n)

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
    genFun.val (ind P.carrier) = algebraMap LP K (toLP (ind P.carrier) P.finSupp_ind_carrier) := by
  rw [genFun.val_of_good P.finSupp_ind_carrier]; exact latVal_T _ _ _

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

/-! ## Primitive data of the tangent cones -/

/-- The primitive integer vector along the edge `i`. -/
def pu (i : ZMod n) : Lat := prim (P.e i)

lemma pu_gcd (i : ZMod n) : Int.gcd (P.pu i).1 (P.pu i).2 = 1 := gcd_prim (P.e_ne_zero i)

lemma toQ_pu (i : ZMod n) : ∃ r : ℚ, 0 < r ∧ toQ (P.pu i) = r • P.e i :=
  ⟨_, prim_scale_pos (P.e_ne_zero i), toQ_prim (P.e_ne_zero i)⟩

/-- `a = u_i` and `b = -u_{i-1}`: the primitive edge generators of the tangent cone at `vᵢ`. -/
def va (i : ZMod n) : Lat := P.pu i
def vb (i : ZMod n) : Lat := -P.pu (i - 1)

/-- `D = det(a, b) > 0`. -/
def Dz (i : ZMod n) : ℤ := detZ (P.va i) (P.vb i)

lemma Dz_pos (i : ZMod n) : 0 < P.Dz i := by
  obtain ⟨r, hr, hr'⟩ := P.toQ_pu i
  obtain ⟨r', hr2, hr2'⟩ := P.toQ_pu (i - 1)
  have h : ((P.Dz i : ℤ) : ℚ) = r * r' * det (P.e (i - 1)) (P.e i) := by
    rw [Dz, ← det_toQ, va, vb, toQ_neg, hr', hr2']
    det_simp; ring
  have : (0 : ℚ) < P.Dz i := by
    rw [h]; exact mul_pos (mul_pos hr hr2) (P.det_e_pos i)
  exact_mod_cast this

/-- `D` as a natural number. -/
def Dn (i : ZMod n) : ℕ := (P.Dz i).toNat

lemma Dn_cast (i : ZMod n) : ((P.Dn i : ℕ) : ℤ) = P.Dz i := Int.toNat_of_nonneg (P.Dz_pos i).le

lemma Dn_pos (i : ZMod n) : 0 < P.Dn i := by have := P.Dz_pos i; unfold Dn; omega

/-- `sᵢ = det(uᵢ, vᵢ)`: the vertex of the transverse cone of the edge `i`. -/
def sv (i : ZMod n) : ℚ := det (toQ (P.pu i)) (P.v i)

lemma sv_pred (i : ZMod n) : det (toQ (P.pu (i - 1))) (P.v i) = P.sv (i - 1) := by
  obtain ⟨r, -, hr⟩ := P.toQ_pu (i - 1)
  have : P.v i = P.v (i - 1) + P.e (i - 1) := by rw [P.e_pred]; abel
  rw [sv, this, det_add_right, hr]
  simp [det_smul_right]
  det_simp; ring

/-- The functional `det(a, x - vᵢ)`. -/
def Fa (i : ZMod n) (x : Lat) : ℚ := detZ (P.va i) x - P.sv i

/-- The functional `det(u_{i-1}, x - vᵢ) = det(x - vᵢ, b)`. -/
def Fb (i : ZMod n) (x : Lat) : ℚ := detZ (P.pu (i - 1)) x - P.sv (i - 1)

lemma Fa_eq (i : ZMod n) (x : Lat) : P.Fa i x = det (toQ (P.va i)) (toQ x - P.v i) := by
  rw [Fa, det_sub_right, det_toQ]; rfl

lemma Fb_eq (i : ZMod n) (x : Lat) :
    P.Fb i x = det (toQ (P.pu (i - 1))) (toQ x - P.v i) := by
  rw [Fb, det_sub_right, det_toQ, P.sv_pred]

/-- The lattice points of the fundamental parallelogram `vᵢ + [0,1) a + [0,1) b`. -/
def boxSet (i : ZMod n) : Set Lat :=
  {x | (0 ≤ P.Fa i x ∧ P.Fa i x < P.Dz i) ∧ (0 ≤ P.Fb i x ∧ P.Fb i x < P.Dz i)}

lemma boxSet_finite (i : ZMod n) : (P.boxSet i).Finite := by
  obtain ⟨r, hr, hr'⟩ := P.toQ_pu i
  obtain ⟨r', hr2, hr2'⟩ := P.toQ_pu (i - 1)
  have hdet : det (toQ (P.va i)) (toQ (P.pu (i - 1))) ≠ 0 := by
    rw [va, hr', hr2']
    have := P.det_e_pos i
    det_simp
    intro h
    have : r * r' * (-(P.e (i - 1)).1 * (P.e i).2 + (P.e (i - 1)).2 * (P.e i).1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact (mul_pos hr hr2).ne' h'
    · linarith
  apply (finite_strip _ _ (P.v i) hdet (P.Dz i)).subset
  rintro x ⟨⟨h1, h2⟩, h3, h4⟩
  rw [P.Fa_eq] at h1 h2
  rw [P.Fb_eq] at h3 h4
  exact ⟨abs_le.mpr ⟨by linarith, h2.le⟩, abs_le.mpr ⟨by linarith, h4.le⟩⟩

/-- The box as a `Finset`. -/
def boxL (i : ZMod n) : Finset Lat := (P.boxSet_finite i).toFinset

lemma mem_boxL (i : ZMod n) (x : Lat) :
    x ∈ P.boxL i ↔ (0 ≤ P.Fa i x ∧ P.Fa i x < P.Dz i) ∧ (0 ≤ P.Fb i x ∧ P.Fb i x < P.Dz i) := by
  simp [boxL, boxSet]

/-! ## Primitive boxes for the tangent cones -/

/-- The scaling `uᵢ = rᵢ eᵢ`. -/
def rq (i : ZMod n) : ℚ := scal (P.e i) / Int.gcd (intDir (P.e i)).1 (intDir (P.e i)).2

lemma rq_pos (i : ZMod n) : 0 < P.rq i := prim_scale_pos (P.e_ne_zero i)

lemma toQ_pu_eq (i : ZMod n) : toQ (P.pu i) = P.rq i • P.e i := toQ_prim (P.e_ne_zero i)

open Classical in
/-- The lattice indicator of the primitive fundamental parallelogram at `vᵢ`. -/
def indL (i : ZMod n) : Lat → ℚ := fun x => if x ∈ P.boxL i then 1 else 0

lemma finSupp_indL (i : ZMod n) : FinSupp (P.indL i) := by
  apply (P.boxL i).finite_toSet.subset
  intro x hx
  by_contra h
  have h' : x ∉ P.boxL i := fun hh => h (Finset.mem_coe.mpr hh)
  exact hx (by simp [indL, h'])

lemma Fb_eq_L (i : ZMod n) (x : Lat) : P.Fb i x = P.rq (i - 1) * P.L (i - 1) (toQ x) := by
  rw [P.Fb_eq, P.toQ_pu_eq, P.L_pred]; det_simp; ring

lemma Fa_eq_L (i : ZMod n) (x : Lat) : P.Fa i x = P.rq i * P.L i (toQ x) := by
  rw [P.Fa_eq, va, P.toQ_pu_eq]; unfold L; det_simp; ring

lemma diffs_ind_cone_prim (i : ZMod n) :
    diffs [P.vb i, P.va i] (ind (P.cone i)) = P.indL i := by
  have hr := P.rq_pos i
  have hr' := P.rq_pos (i - 1)
  have hFb : ∀ x, (detZ x (P.vb i) : ℚ) - P.sv (i - 1) = P.Fb i x := fun x => by
    simp only [Fb, vb, detZ, Prod.fst_neg, Prod.snd_neg]; push_cast; ring
  apply diffs_quadrant (P.Dz_pos i)
  · intro x
    rw [hFb, show (detZ (P.va i) x : ℚ) - P.sv i = P.Fa i x from rfl]
    have e : toQ x ∈ P.cone i ↔ 0 ≤ P.Fb i x ∧ 0 ≤ P.Fa i x := by
      rw [P.Fb_eq_L, P.Fa_eq_L]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨mul_nonneg hr'.le h1, mul_nonneg hr.le h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨nonneg_of_mul_nonneg_right (by linarith) hr', nonneg_of_mul_nonneg_right
          (by linarith) hr⟩
    exact chi_eq_ite e
  · intro x
    rw [hFb, show (detZ (P.va i) x : ℚ) - P.sv i = P.Fa i x from rfl]
    exact ite_iff (by rw [mem_boxL]; exact and_comm)

lemma pu_ne_zero (i : ZMod n) : P.pu i ≠ 0 := by
  intro h
  have := P.pu_gcd i
  rw [h] at this
  simp at this

lemma toFinset_indL (i : ZMod n) : (P.finSupp_indL i).toFinset = P.boxL i := by
  ext x
  rw [Set.Finite.mem_toFinset, Function.mem_support]
  unfold indL
  split_ifs with h <;> simp [h]

/-! ## Brion's theorem -/

lemma ind_carrier_eq :
    ind P.carrier =
      (∑ i, ind (P.cone i) - ∑ i, ind (P.halfPlane i)) + fun _ => (1 : ℚ) := by
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  exact P.indicator_identity (toQ x)

lemma ab_ne_zero (i : ZMod n) : ∀ v ∈ [P.vb i, P.va i], v ≠ 0 := by
  simp [vb, va, P.pu_ne_zero]

lemma admissible_cone (i : ZMod n) : Admissible (ind (P.cone i)) :=
  ⟨_, P.ab_ne_zero i, by rw [P.diffs_ind_cone_prim i]; exact P.finSupp_indL i⟩

/-- **Brion's theorem** for every lattice-sum valuation `φ`: `S(P) = ∑ᵢ S(Cᵢ)`. -/
theorem brion_val {F : Type*} [Field F] (φ : LP →+* F)
    (hφ : ∀ v : Lat, v ≠ 0 → φ (1 - zz v) ≠ 0) :
    (latVal φ hφ).val (ind P.carrier) = ∑ i, (latVal φ hφ).val (ind (P.cone i)) :=
  (latVal φ hφ).val_brion P.ind_carrier_eq (fun i => P.admissible_cone i)
    (fun i => ⟨_, intDir_ne_zero (P.e_ne_zero i), P.diff_ind_halfPlane i⟩)
    (show ((1, 0) : Lat) ≠ 0 by simp)

/-- **Brion's theorem** for a rational polygon: the lattice-point generating function of `P` is
the sum of those of its tangent cones, as rational functions. -/
theorem brion : genFun.val (ind P.carrier) = ∑ i, genFun.val (ind (P.cone i)) :=
  P.brion_val _ _

/-- The generating function of the tangent cone at `vᵢ`, with `a = uᵢ`, `b = -u_{i-1}` its
primitive edge generators and `Πᵢ = vᵢ + [0,1) a + [0,1) b`:
`S(Cᵢ) = (∑_{x ∈ Πᵢ ∩ ℤ²} z^x) / ((1 - z^b) (1 - z^a))`. -/
theorem genFun_cone (i : ZMod n) :
    genFun.val (ind (P.cone i)) =
      algebraMap LP K (toLP (P.indL i) (P.finSupp_indL i)) /
        algebraMap LP K ((1 - zz (P.vb i)) * (1 - zz (P.va i))) := by
  rw [genFun, latVal_eq _ _ _ (P.ab_ne_zero i)
      (by rw [P.diffs_ind_cone_prim i]; exact P.finSupp_indL i),
    toLP_congr (P.diffs_ind_cone_prim i) _ (P.finSupp_indL i)]
  simp [latVal_ε]

/-- **Brion's theorem**, explicit form: in `ℚ(z₁, z₂)`,
`∑_{x ∈ P ∩ ℤ²} z^x = ∑ᵢ (∑_{x ∈ Πᵢ ∩ ℤ²} z^x) / ((1 - z^{bᵢ}) (1 - z^{aᵢ}))`. -/
theorem brion_explicit :
    algebraMap LP K (toLP (ind P.carrier) P.finSupp_ind_carrier) =
      ∑ i, algebraMap LP K (toLP (P.indL i) (P.finSupp_indL i)) /
        algebraMap LP K ((1 - zz (P.vb i)) * (1 - zz (P.va i))) := by
  rw [← P.genFun_carrier, P.brion]
  exact Finset.sum_congr rfl fun i _ => P.genFun_cone i

end Polygon

end Brion2D
