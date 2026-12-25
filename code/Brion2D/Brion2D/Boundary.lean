import Brion2D.Pick

/-!
# Boundary lattice points and Pick's theorem in its classical form

The boundary of a convex polygon is the disjoint union of the half-open edges `[vᵢ, vᵢ₊₁)`
(`Polygon.mem_halfEdge_iff`, `Polygon.halfEdge_unique`, `Polygon.halfEdge_cover`). For a lattice
polygon the half-open edge `[vᵢ, vᵢ₊₁)` contains exactly `ℓᵢ` lattice points, `ℓᵢ` the lattice
length, so `∑ᵢ ℓᵢ = #(∂P ∩ ℤ²)` (`Polygon.card_bdPts`), and Pick's theorem takes the form
`#(P ∩ ℤ²) = Area(P) + #(∂P ∩ ℤ²)/2 + 1` (`Polygon.pick_boundary`).
-/

open Finset

noncomputable section

namespace Brion2D

namespace Polygon

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n : ℕ} [NeZero n] (P : Polygon K n)

/-- `Lⱼ(vₘ) ≥ 0`, with equality exactly for `m ∈ {j, j+1}`. -/
lemma L_v_pos {j m : ZMod n} (h1 : m ≠ j) (h2 : m ≠ j + 1) : 0 < P.L j (P.v m) :=
  P.convex j m h1 h2

lemma L_v_self (j : ZMod n) : P.L j (P.v j) = 0 := by simp [L, det]

lemma L_v_succ (j : ZMod n) : P.L j (P.v (j + 1)) = 0 := by
  simp only [L, e]; simp [det]; ring

lemma L_v_nonneg (j m : ZMod n) : 0 ≤ P.L j (P.v m) := by
  by_cases h1 : m = j
  · rw [h1, L_v_self]
  by_cases h2 : m = j + 1
  · rw [h2, L_v_succ]
  exact (P.L_v_pos h1 h2).le

/-- `L` is affine along an edge. -/
lemma L_edge (m i : ZMod n) (t : K) :
    P.L m (P.v i + t • P.e i) = (1 - t) * P.L m (P.v i) + t * P.L m (P.v (i + 1)) := by
  simp only [L, e, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

lemma L_succ_v (i : ZMod n) : P.L (i + 1) (P.v i) = det (P.e i) (P.e (i + 1)) := by
  simp only [L, e]; simp [det]; ring

lemma det_e_succ_pos (i : ZMod n) : 0 < det (P.e i) (P.e (i + 1)) := by
  have := P.det_e_pos (i + 1); rwa [add_sub_cancel_right] at this

/-- A point on the line of the edge `eᵢ` is `vᵢ + t eᵢ` with `t = L_{i-1}(y)/det(e_{i-1}, eᵢ)`. -/
lemma on_line {i : ZMod n} {y : K × K} (h : P.L i y = 0) :
    y = P.v i + (P.L (i - 1) y / det (P.e (i - 1)) (P.e i)) • P.e i := by
  have hD := (P.det_e_pos i).ne'
  rw [P.L_pred]
  unfold L at h
  set a := P.e (i - 1)
  set b := P.e i
  set w := y - P.v i with hw
  have H1 : det a b * w.1 = det a w * b.1 := by
    simp only [det] at h ⊢; linear_combination -a.1 * h
  have H2 : det a b * w.2 = det a w * b.2 := by
    simp only [det] at h ⊢; linear_combination -a.2 * h
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [div_mul_eq_mul_div, ← H1, mul_div_cancel_left₀ _ hD, hw, Prod.fst_sub]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, ← H2, mul_div_cancel_left₀ _ hD, hw, Prod.snd_sub]; ring

/-- The half-open edge `[vᵢ, vᵢ₊₁)` inside `P` is cut out by `Lᵢ = 0 < Lᵢ₊₁`. -/
lemma mem_halfEdge_iff (i : ZMod n) (y : K × K) :
    (y ∈ P.carrier ∧ P.L i y = 0 ∧ 0 < P.L (i + 1) y) ↔
      ∃ t : K, 0 ≤ t ∧ t < 1 ∧ y = P.v i + t • P.e i := by
  constructor
  · rintro ⟨hc, h0, h1⟩
    refine ⟨_, div_nonneg (hc (i - 1)) (P.det_e_pos i).le, ?_, P.on_line h0⟩
    have := P.on_line h0
    rw [this, L_edge, L_succ_v, L_v_self, mul_zero, add_zero] at h1
    have h2 := P.det_e_succ_pos i
    by_contra hc'; push_neg at hc'
    nlinarith
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨fun m => ?_, ?_, ?_⟩
    · rw [L_edge]
      have := P.L_v_nonneg m i; have := P.L_v_nonneg m (i + 1)
      have : 0 < 1 - t := by linarith
      positivity
    · rw [L_edge, L_v_self, L_v_succ]; ring
    · rw [L_edge, L_succ_v, L_v_self, mul_zero, add_zero]
      exact mul_pos (by linarith) (P.det_e_succ_pos i)

/-- A point lies on at most one half-open edge. -/
lemma halfEdge_unique {i j : ZMod n} {y : K × K}
    (hi : y ∈ P.carrier ∧ P.L i y = 0 ∧ 0 < P.L (i + 1) y)
    (hj : y ∈ P.carrier ∧ P.L j y = 0 ∧ 0 < P.L (j + 1) y) : i = j := by
  obtain ⟨t, ht0, ht1, rfl⟩ := (P.mem_halfEdge_iff i _).mp hi
  have h := hj.2.1
  rw [L_edge] at h
  have a := P.L_v_nonneg j i
  have b := P.L_v_nonneg j (i + 1)
  have hz : P.L j (P.v i) = 0 := by nlinarith [mul_nonneg ht0 b]
  by_contra hij
  by_cases h2 : i = j + 1
  · have := hj.2.2
    rw [← h2, L_edge, L_v_self, L_v_succ] at this
    linarith
  · exact (P.L_v_pos (j := j) (m := i) hij h2).ne' hz

/-- Every boundary point lies on some half-open edge. -/
lemma halfEdge_cover {i : ZMod n} {y : K × K} (hc : y ∈ P.carrier) (h : P.L i y = 0) :
    ∃ j, y ∈ P.carrier ∧ P.L j y = 0 ∧ 0 < P.L (j + 1) y := by
  by_cases h1 : 0 < P.L (i + 1) y
  · exact ⟨i, hc, h, h1⟩
  · have hy := P.on_line h
    set t := P.L (i - 1) y / det (P.e (i - 1)) (P.e i)
    have h1' : P.L (i + 1) y = 0 := le_antisymm (not_lt.mp h1) (hc _)
    rw [hy, L_edge, L_succ_v, L_v_self, mul_zero, add_zero] at h1'
    have ht : t = 1 := by
      rcases mul_eq_zero.mp h1' with h' | h'
      · linarith
      · exact absurd h' (P.det_e_succ_pos i).ne'
    have hyv : y = P.v (i + 1) := by rw [hy, ht, one_smul, e]; abel
    refine ⟨i + 1, hc, by rw [hyv, L_v_self], ?_⟩
    rw [hyv]
    exact P.L_v_pos (zmod_add_one_ne P.three_le _).symm (zmod_add_two_ne P.three_le _).symm

end Ordered

/-! ## Lattice polygons -/

variable {n : ℕ} [NeZero n] {P : Polygon ℚ n}

lemma toQ_zsmul (m : ℤ) (p : Lat) : toQ (m • p) = (m : ℚ) • toQ p :=
  Prod.ext (by simp [toQ]) (by simp [toQ])

lemma toQ_add' (x y : Lat) : toQ (x + y) = toQ x + toQ y :=
  Prod.ext (by simp [toQ]) (by simp [toQ])

/-- For a lattice polygon, `eᵢ = ℓᵢ uᵢ` with `ℓᵢ` a positive integer, the lattice length. -/
lemma edge_lattice (hP : P.IsLattice) (i : ZMod n) :
    ∃ k : ℕ, 0 < k ∧ P.e i = (k : ℚ) • toQ (P.pu i) ∧ P.len i = k := by
  obtain ⟨w, hw⟩ := hP i
  obtain ⟨w', hw'⟩ := hP (i + 1)
  have hE : P.e i = toQ (w' - w) := by rw [e, hw, hw', toQ_sub]
  have hpu := P.toQ_pu_eq i
  have hq : toQ (P.pu i) ≠ 0 := toQ_ne_zero (P.pu_ne_zero i)
  obtain ⟨m, hm⟩ := detZ_ker (P.pu_gcd i) (y := w' - w) (by
    have : ((detZ (P.pu i) (w' - w) : ℤ) : ℚ) = 0 := by
      rw [← det_toQ, ← hE, hpu, det_smul_left', det_self, mul_zero]
    exact_mod_cast this)
  have hE' : P.e i = (m : ℚ) • toQ (P.pu i) := by rw [hE, hm, toQ_zsmul]
  have hrm : P.rq i * m = 1 := by
    have : toQ (P.pu i) = (P.rq i * m) • toQ (P.pu i) := by
      conv_lhs => rw [hpu, hE', smul_smul]
    exact (smul_left_injective ℚ hq (this.symm.trans (one_smul ℚ _).symm))
  have hr := P.rq_pos i
  have hm0 : (0 : ℚ) < m := by
    by_contra h; push_neg at h; nlinarith
  have hm0' : 0 < m := by exact_mod_cast hm0
  refine ⟨m.toNat, by omega, ?_, ?_⟩
  · rw [hE']; congr 1; exact_mod_cast (Int.toNat_of_nonneg hm0'.le).symm
  · rw [len, show ((m.toNat : ℕ) : ℝ) = ((m : ℚ) : ℝ) by
      rw [show ((m.toNat : ℕ) : ℝ) = ((m.toNat : ℤ) : ℝ) from rfl, Int.toNat_of_nonneg hm0'.le];
      norm_cast]
    rw [div_eq_iff (by exact_mod_cast hr.ne')]
    exact_mod_cast (by linarith : (1 : ℚ) = m * P.rq i)

variable (P)

/-- The lattice points on the boundary of `P`. -/
def bdPts : Finset Lat := P.latPts.filter fun x => ∃ i, P.L i (toQ x) = 0

/-- The lattice points of the half-open edge `[vᵢ, vᵢ₊₁)`. -/
def halfEdgePts (i : ZMod n) : Finset Lat :=
  P.latPts.filter fun x => P.L i (toQ x) = 0 ∧ 0 < P.L (i + 1) (toQ x)

variable {P}

lemma mem_halfEdgePts {i : ZMod n} {x : Lat} :
    x ∈ P.halfEdgePts i ↔ toQ x ∈ P.carrier ∧ P.L i (toQ x) = 0 ∧ 0 < P.L (i + 1) (toQ x) := by
  rw [halfEdgePts, mem_filter, mem_latPts]

/-- The half-open edge `[vᵢ, vᵢ₊₁)` contains `ℓᵢ` lattice points. -/
lemma card_halfEdgePts (hP : P.IsLattice) (i : ZMod n) :
    ((P.halfEdgePts i).card : ℝ) = P.len i := by
  obtain ⟨w, hw⟩ := hP i
  obtain ⟨k, hk, hek, hlen⟩ := edge_lattice hP i
  have hq : toQ (P.pu i) ≠ 0 := toQ_ne_zero (P.pu_ne_zero i)
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hinj : Function.Injective fun j : ℕ => w + (j : ℤ) • P.pu i := by
    intro a b hab
    have : ((a : ℤ) - b) • P.pu i = 0 := by
      simp only at hab; rw [sub_smul, add_left_cancel hab, sub_self]
    have := smul_eq_zero_lat (P.pu_ne_zero i) this
    omega
  have hset : P.halfEdgePts i = (range k).map ⟨_, hinj⟩ := by
    ext x
    rw [mem_halfEdgePts, P.mem_halfEdge_iff, mem_map]
    simp only [mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨t, ht0, ht1, hx⟩
      rw [hw, hek, smul_smul] at hx
      have hx' : toQ (x - w) = (t * k) • toQ (P.pu i) := by rw [toQ_sub, hx]; abel
      obtain ⟨m, hm⟩ := detZ_ker (P.pu_gcd i) (y := x - w) (by
        have : ((detZ (P.pu i) (x - w) : ℤ) : ℚ) = 0 := by
          rw [← det_toQ, hx', det_smul_right, det_self, mul_zero]
        exact_mod_cast this)
      have hmt : (m : ℚ) = t * k := by
        rw [hm, toQ_zsmul] at hx'
        exact smul_left_injective ℚ hq hx'
      have h0 : (0 : ℚ) ≤ m := by rw [hmt]; positivity
      have h1 : (m : ℚ) < k := by rw [hmt]; nlinarith
      have h0' : 0 ≤ m := by exact_mod_cast h0
      have h1' : m < k := by exact_mod_cast h1
      refine ⟨m.toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg h0', ← hm]; abel
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j / k, by positivity, (div_lt_one hkq).mpr (by exact_mod_cast hj), ?_⟩
      rw [toQ_add', toQ_zsmul, hw, hek, smul_smul, div_mul_cancel₀ _ hkq.ne']
      norm_cast
  rw [hset, card_map, card_range, hlen]

/-- **The boundary count**: `#(∂P ∩ ℤ²) = ∑ᵢ ℓᵢ`. -/
theorem card_bdPts (hP : P.IsLattice) : (P.bdPts.card : ℝ) = ∑ i, P.len i := by
  have hset : P.bdPts = univ.biUnion P.halfEdgePts := by
    ext x
    rw [bdPts, mem_filter, mem_latPts, mem_biUnion]
    constructor
    · rintro ⟨hc, i, hi⟩
      obtain ⟨j, hj⟩ := P.halfEdge_cover hc hi
      exact ⟨j, mem_univ _, mem_halfEdgePts.mpr hj⟩
    · rintro ⟨j, -, hj⟩
      rw [mem_halfEdgePts] at hj
      exact ⟨hj.1, j, hj.2.1⟩
  rw [hset, card_biUnion]
  · push_cast
    exact sum_congr rfl fun i _ => card_halfEdgePts hP i
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x hi hj
    exact hij (P.halfEdge_unique (mem_halfEdgePts.mp hi) (mem_halfEdgePts.mp hj))

/-- **Pick's theorem**, classical form, derived through any complement map `cm`:
`#(P ∩ ℤ²) = Area(P) + #(∂P ∩ ℤ²)/2 + 1`. -/
theorem pick_boundary_of_cm (cm : ComplementMap) (hP : P.IsLattice) :
    (P.latPts.card : ℝ) = (∫ _ in P.toReal.carrier, (1 : ℝ)) + (P.bdPts.card : ℝ) / 2 + 1 := by
  rw [pick_of_cm cm hP, card_bdPts hP]; ring

/-- **Pick's theorem**: `#(P ∩ ℤ²) = Area(P) + #(∂P ∩ ℤ²)/2 + 1`. -/
theorem pick_boundary (hP : P.IsLattice) :
    (P.latPts.card : ℝ) = (∫ _ in P.toReal.carrier, (1 : ℝ)) + (P.bdPts.card : ℝ) / 2 + 1 :=
  pick_boundary_of_cm stdCM hP

end Polygon

end Brion2D
