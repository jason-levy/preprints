import Brion2D.Imports

/-!
# Convex polygons and the Brianchon–Gram identity

A convex polygon over an ordered field `K` (in practice `ℚ` or `ℝ`) is given by its vertices
`v : ZMod n → K × K` in counterclockwise order,
with the strict convexity condition that every vertex other than `v i`, `v (i+1)` lies strictly
to the left of the directed edge `v i → v (i+1)`.

The main result of this file is the Brianchon–Gram identity for indicator functions
(`Polygon.indicator_identity`):
`χ(P) = ∑ᵢ χ(Cᵢ) - ∑ᵢ χ(Hᵢ) + χ(K²)`,
where `Cᵢ` is the tangent cone at the vertex `v i` and `Hᵢ` the supporting half-plane of the
edge `[v i, v (i+1)]`.
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace Brion2D

/-! ## The determinant on `R²` -/

section Det

variable {R : Type*} [CommRing R]

/-- The determinant `det a b = a₁ b₂ - a₂ b₁`. -/
def det (a b : R × R) : R := a.1 * b.2 - a.2 * b.1

/-- Unfold `det` and the componentwise operations on `ℚ × ℚ`. -/
macro "det_simp" : tactic =>
  `(tactic| simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at *)

@[simp] lemma det_self (a : R × R) : det a a = 0 := by det_simp; ring

@[simp] lemma det_zero_right (a : R × R) : det a 0 = 0 := by det_simp; ring

lemma det_swap (a b : R × R) : det b a = -det a b := by det_simp; ring

lemma det_add_right (a b c : R × R) : det a (b + c) = det a b + det a c := by det_simp; ring

lemma det_sub_right (a b c : R × R) : det a (b - c) = det a b - det a c := by det_simp; ring

lemma det_smul_right (a b : R × R) (t : R) : det a (t • b) = t * det a b := by det_simp; ring

lemma det_neg_right (a b : R × R) : det a (-b) = -det a b := by det_simp; ring

/-- The 2D Cramer identity, in the form used for the tangent-line argument. -/
lemma cramer (c a w u : R × R) :
    det c a * det w u = det w a * det c u + det c w * det a u := by det_simp; ring

end Det

/-! ## Arithmetic in `ZMod n` -/

section ZModAux

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma zmod_natCast_ne_zero {k : ℕ} (hk0 : 0 < k) (hk : k < n) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hk0 h) (by omega)

lemma zmod_one_ne_zero (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  have := zmod_natCast_ne_zero (n := n) (k := 1) (by norm_num) (by omega)
  simpa using this

lemma zmod_two_ne_zero (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have := zmod_natCast_ne_zero (n := n) (k := 2) (by norm_num) (by omega)
  simpa using this

lemma zmod_add_one_ne (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  intro h; exact zmod_one_ne_zero hn (by linear_combination h)

lemma zmod_add_one_ne_sub_one (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i - 1 := by
  intro h; exact zmod_two_ne_zero hn (by linear_combination h)

lemma zmod_add_two_ne (hn : 3 ≤ n) (i : ZMod n) : i + 1 + 1 ≠ i := by
  intro h; exact zmod_two_ne_zero hn (by linear_combination h)

lemma sum_shift {M : Type*} [AddCommMonoid M] (f : ZMod n → M) :
    ∑ i, f (i + 1) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f

/-- In a cyclic sequence of truth values that takes both values, there is a place where it
switches from false to true. -/
lemma exists_switch (p : ZMod n → Prop) (h0 : ∃ i, ¬ p i) (h1 : ∃ k, p k) :
    ∃ j, p j ∧ ¬ p (j - 1) := by
  by_contra H
  push_neg at H
  obtain ⟨i, hi⟩ := h0
  obtain ⟨k, hk⟩ := h1
  have key : ∀ m : ℕ, ¬ p (i + m) := by
    intro m
    induction m with
    | zero => simpa using hi
    | succ m ih =>
      intro hm
      apply ih
      have := H (i + (m + 1 : ℕ)) hm
      have e : i + ((m + 1 : ℕ) : ZMod n) - 1 = i + (m : ZMod n) := by push_cast; ring
      rwa [e] at this
  apply key (k - i).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel]

end ZModAux

/-! ## Indicator functions -/

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Classical in
/-- The indicator function of a subset of `K²`, with values in `ℚ`. -/
def chi (s : Set (K × K)) (x : K × K) : ℚ := if x ∈ s then 1 else 0

lemma chi_of_mem {s : Set (K × K)} {x : K × K} (h : x ∈ s) : chi s x = 1 := by
  classical simp [chi, h]

lemma chi_of_not_mem {s : Set (K × K)} {x : K × K} (h : x ∉ s) : chi s x = 0 := by
  classical simp [chi, h]

lemma ite_iff {R : Type*} [Zero R] [One R] {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : R) else 0) = if q then 1 else 0 := if_congr h rfl rfl

lemma chi_eq_ite {s : Set (K × K)} {x : K × K} {p : Prop} [Decidable p] (h : x ∈ s ↔ p) :
    chi s x = if p then 1 else 0 := by
  classical exact ite_iff h

/-! ## Polygons -/

/-- A strictly convex polygon with `n ≥ 3` vertices listed counterclockwise. -/
structure Polygon (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) [NeZero n] where
  /-- The vertices. -/
  v : ZMod n → K × K
  three_le : 3 ≤ n
  /-- Every other vertex lies strictly to the left of each directed edge. -/
  convex : ∀ i j : ZMod n, j ≠ i → j ≠ i + 1 → 0 < det (v (i + 1) - v i) (v j - v i)

namespace Polygon

variable {n : ℕ} [NeZero n] (P : Polygon K n)

/-- The edge vector from `v i` to `v (i+1)`. -/
def e (i : ZMod n) : K × K := P.v (i + 1) - P.v i

/-- The affine function cutting out the supporting half-plane of the edge `i`. -/
def L (i : ZMod n) (x : K × K) : K := det (P.e i) (x - P.v i)

/-- The closed supporting half-plane of the edge `i`. -/
def halfPlane (i : ZMod n) : Set (K × K) := {x | 0 ≤ P.L i x}

/-- The polygon itself, as a subset of `K²`. -/
def carrier : Set (K × K) := {x | ∀ i, 0 ≤ P.L i x}

/-- The tangent cone (supporting cone) of the polygon at the vertex `v i`. -/
def cone (i : ZMod n) : Set (K × K) := P.halfPlane (i - 1) ∩ P.halfPlane i

/-- Twice the area of the polygon. -/
def area2 : K := ∑ i, det (P.v i) (P.v (i + 1))

lemma v_pred_add (i : ZMod n) : P.v (i - 1 + 1) = P.v i := by rw [sub_add_cancel]

lemma e_pred (i : ZMod n) : P.e (i - 1) = P.v i - P.v (i - 1) := by
  rw [e, P.v_pred_add]

/-- Consecutive edges turn left. -/
lemma det_e_pos (i : ZMod n) : 0 < det (P.e (i - 1)) (P.e i) := by
  have h := P.convex (i - 1) (i + 1) (zmod_add_one_ne_sub_one P.three_le i)
    (by rw [sub_add_cancel]; exact zmod_add_one_ne P.three_le i)
  rw [P.v_pred_add] at h
  rw [P.e_pred, e]
  det_simp
  linarith

lemma e_ne_zero (i : ZMod n) : P.e i ≠ 0 := by
  intro h
  have := P.det_e_pos i
  rw [h, det_zero_right] at this
  exact lt_irrefl _ this

lemma L_pred (i : ZMod n) (x : K × K) : P.L (i - 1) x = det (P.e (i - 1)) (x - P.v i) := by
  rw [L, P.e_pred]; det_simp; ring

/-- The sum of the edge functionals is the constant `area2`. -/
lemma sum_L (x : K × K) : ∑ i, P.L i x = P.area2 := by
  have h : ∀ i, P.L i x = det (P.v (i + 1)) x - det (P.v i) x + det (P.v i) (P.v (i + 1)) := by
    intro i; rw [L, e]; det_simp; ring
  simp only [h, sum_add_distrib, sum_sub_distrib, area2]
  rw [show ∑ i, det (P.v (i + 1)) x = ∑ i, det (P.v i) x from
    sum_shift (fun i => det (P.v i) x)]
  ring

lemma area2_pos : 0 < P.area2 := by
  have h : P.area2 = ∑ i, det (P.e i) (P.v 0 - P.v i) := by
    have h' : ∀ i, det (P.e i) (P.v 0 - P.v i) =
        det (P.v i) (P.v (i + 1)) - det (P.v i) (P.v 0) + det (P.v (i + 1)) (P.v 0) := by
      intro i; rw [e]; det_simp; ring
    simp only [h', sum_add_distrib, sum_sub_distrib, area2]
    rw [show ∑ i, det (P.v (i + 1)) (P.v 0) = ∑ i, det (P.v i) (P.v 0) from
      sum_shift (fun i => det (P.v i) (P.v 0))]
    ring
  rw [h]
  apply Finset.sum_pos'
  · intro i _
    by_cases h0 : (0 : ZMod n) = i
    · rw [← h0, sub_self, det_zero_right]
    by_cases h1 : (0 : ZMod n) = i + 1
    · rw [h1, e, det_self]
    exact (P.convex i 0 h0 h1).le
  · refine ⟨1, mem_univ _, P.convex 1 0 ?_ ?_⟩
    · exact fun h => zmod_one_ne_zero P.three_le h.symm
    · intro h
      exact zmod_two_ne_zero P.three_le (by linear_combination -h)

/-- No point is strictly outside all supporting half-planes. -/
lemma exists_L_nonneg (x : K × K) : ∃ i, 0 ≤ P.L i x := by
  by_contra H
  push_neg at H
  have h1 : 0 < ∑ i, -P.L i x :=
    Finset.sum_pos (fun i _ => neg_pos.mpr (H i)) univ_nonempty
  rw [sum_neg_distrib, P.sum_L] at h1
  linarith [P.area2_pos]

lemma L_le_area2 {x : K × K} (hx : x ∈ P.carrier) (i : ZMod n) : P.L i x ≤ P.area2 := by
  rw [← P.sum_L x]
  exact Finset.single_le_sum (f := fun j => P.L j x) (fun j _ => hx j) (mem_univ i)

/-- If the edge `j` is the first edge (in counterclockwise order) whose half-plane contains `x`,
then all vertices lie weakly to the right of the line from `v j` towards `x`, strictly so for
vertices other than `v j` and `v (j+1)`. -/
lemma tangent_side {x : K × K} {j m : ZMod n} (hj : 0 ≤ P.L j x) (hj' : P.L (j - 1) x < 0)
    (hm : m ≠ j) :
    det (x - P.v j) (P.v m - P.v j) ≤ 0 ∧
      (m ≠ j + 1 → det (x - P.v j) (P.v m - P.v j) < 0) := by
  set c := P.e (j - 1)
  set a := P.e j
  set w := x - P.v j
  set u := P.v m - P.v j
  have h1 : det c w < 0 := by rw [P.L_pred] at hj'; exact hj'
  have h2 : 0 ≤ det a w := hj
  have h3 : 0 < det c a := P.det_e_pos j
  have h4 : 0 ≤ det c u := by
    by_cases hm' : m = j - 1
    · have : u = -c := by simp only [u, c, P.e_pred, hm', neg_sub]
      rw [this, det_neg_right, det_self, neg_zero]
    · have := P.convex (j - 1) m hm' (by rw [sub_add_cancel]; exact hm)
      rw [P.v_pred_add] at this
      have e1 : det c u = det (P.v j - P.v (j - 1)) (P.v m - P.v (j - 1)) := by
        simp only [c, u, P.e_pred]; det_simp; ring
      rw [e1]; exact this.le
  have h5 : ∀ hm1 : m ≠ j + 1, 0 < det a u := fun hm1 => P.convex j m hm hm1
  have h5' : 0 ≤ det a u := by
    by_cases hm1 : m = j + 1
    · have : u = a := by simp only [u, a, e, hm1]
      rw [this, det_self]
    · exact (h5 hm1).le
  have key := cramer c a w u
  have hwa : det w a = -det a w := det_swap a w
  refine ⟨?_, fun hm1 => ?_⟩
  · by_contra hc
    push_neg at hc
    nlinarith [mul_pos h3 hc, mul_nonneg h2 h4, mul_nonneg (neg_nonneg.mpr h1.le) h5']
  · by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg h3.le hc, mul_nonneg h2 h4, mul_pos (neg_pos.mpr h1) (h5 hm1)]

/-- There is at most one edge where the half-plane membership of `x` switches from false to
true. -/
lemma switch_unique {x : K × K} {j k : ZMod n} (hj : 0 ≤ P.L j x) (hj' : P.L (j - 1) x < 0)
    (hk : 0 ≤ P.L k x) (hk' : P.L (k - 1) x < 0) : j = k := by
  by_contra hjk
  have A := P.tangent_side hj hj' (m := k) (Ne.symm hjk)
  have B := P.tangent_side hk hk' (m := j) hjk
  have rel : det (x - P.v k) (P.v j - P.v k) = -det (x - P.v j) (P.v k - P.v j) := by
    det_simp; ring
  by_cases hkj : k = j + 1
  · have hjk2 : j ≠ k + 1 := by
      rw [hkj]; exact fun h => zmod_add_two_ne P.three_le j h.symm
    have := B.2 hjk2
    rw [rel] at this
    linarith [A.1]
  · have := A.2 hkj
    have := B.1
    rw [rel] at this
    linarith

/-- **Brianchon–Gram identity** for a polygon, pointwise on `K²`:
`χ(P) = ∑ᵢ χ(Cᵢ) - ∑ᵢ χ(Hᵢ) + 1`. -/
theorem indicator_identity (x : K × K) :
    chi P.carrier x = ∑ i, chi (P.cone i) x - ∑ i, chi (P.halfPlane i) x + 1 := by
  have key : ∑ i, (chi (P.halfPlane i) x - chi (P.cone i) x) = 1 - chi P.carrier x := by
    by_cases hx : x ∈ P.carrier
    · rw [chi_of_mem hx, sub_self]
      apply Finset.sum_eq_zero
      intro i _
      rw [chi_of_mem (hx i), chi_of_mem (show x ∈ P.cone i from ⟨hx (i - 1), hx i⟩), sub_self]
    · rw [chi_of_not_mem hx, sub_zero]
      have h0 : ∃ i, ¬ (0 ≤ P.L i x) := by
        by_contra H; push_neg at H; exact hx H
      obtain ⟨j, hj, hj'⟩ := exists_switch (fun i => 0 ≤ P.L i x) h0 (P.exists_L_nonneg x)
      push_neg at hj'
      rw [Finset.sum_eq_single j]
      · rw [chi_of_mem (show x ∈ P.halfPlane j from hj),
          chi_of_not_mem (show x ∉ P.cone j from fun h => absurd h.1 (not_le.mpr hj')), sub_zero]
      · intro i _ hij
        by_cases hi : x ∈ P.halfPlane i
        · by_cases hi' : x ∈ P.halfPlane (i - 1)
          · rw [chi_of_mem hi, chi_of_mem (show x ∈ P.cone i from ⟨hi', hi⟩), sub_self]
          · exact absurd (P.switch_unique hi (not_le.mp hi') hj hj') hij
        · rw [chi_of_not_mem hi, chi_of_not_mem (show x ∉ P.cone i from fun h => hi h.2),
            sub_self]
      · intro h; exact absurd (mem_univ j) h
  rw [sum_sub_distrib] at key
  linarith

end Polygon

end Ordered

end Brion2D
