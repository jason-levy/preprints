import Brion2D.DiffVal

/-!
# Rational generating functions of functions on `ℤ²`

We work in the ring `LP = ℚ[ℤ²]` of Laurent polynomials in two variables and its fraction
field `K`. Write `z^m` for the monomial of `m ∈ ℤ²`.

For any ring homomorphism `φ : ℚ[ℤ²] → F` to a field with `φ(1 - z^v) ≠ 0` for `v ≠ 0`, the
lattice sum `f ↦ φ(∑ₓ f x · z^x)` on finitely supported `f` is a difference-operator valuation
(`latVal φ`): `Δ_v` corresponds to multiplication by `1 - z^v`. Its extension to admissible `f`
(those made finitely supported by finitely many nonzero difference operators) is

`(latVal φ).val f = φ(∑ₓ (Δ_{v₁}⋯Δ_{v_k} f) x · z^x) / ∏ⱼ (1 - φ(z^{vⱼ}))`.

For `φ` the inclusion `ℚ[ℤ²] → ℚ(z₁, z₂)` this is the rational generating function `genFun`, the
algebraic form of Lawrence–Khovanskii–Pukhlikov's valuation `S` in dimension 2; the
substitution `z^m ↦ e^{t⟨ξ,m⟩}` gives the same valuation in `Frac(A⟦t⟧)` (`epsVal`, in
`ExpEM.lean`).
-/

open Finset

noncomputable section

namespace Brion2D

/-- The lattice `ℤ²`. -/
abbrev Lat := ℤ × ℤ

/-- Laurent polynomials in two variables, `ℚ[ℤ²]`. -/
abbrev LP := AddMonoidAlgebra ℚ Lat

/-- The field of rational functions in two variables. -/
abbrev K := FractionRing LP

/-- The monomial `z^v`. -/
def zz (v : Lat) : LP := AddMonoidAlgebra.single v 1

/-! ## Finitely supported functions and Laurent polynomials -/

/-- `f` has finite support. -/
abbrev FinSupp (f : Lat → ℚ) : Prop := (Function.support f).Finite

lemma finSupp_zero : FinSupp (0 : Lat → ℚ) := by
  simp [FinSupp]

lemma FinSupp.add {f g : Lat → ℚ} (hf : FinSupp f) (hg : FinSupp g) : FinSupp (f + g) :=
  (hf.union hg).subset (Function.support_add f g)

lemma FinSupp.neg {f : Lat → ℚ} (hf : FinSupp f) : FinSupp (-f) := by
  refine hf.subset fun x hx => ?_
  simp only [Function.mem_support, Pi.neg_apply, ne_eq, neg_eq_zero] at hx ⊢
  exact hx

lemma FinSupp.diff (v : Lat) {f : Lat → ℚ} (hf : FinSupp f) : FinSupp (diff v f) := by
  apply (hf.union (hf.image (· + v))).subset
  intro x hx
  rw [Function.mem_support] at hx
  by_cases h1 : f x = 0
  · right
    refine ⟨x - v, ?_, by simp⟩
    rw [Function.mem_support]
    intro h2
    apply hx
    simp [Brion2D.diff, h1, h2]
  · left; exact h1

/-- The Laurent polynomial `∑ₓ f x · z^x` of a finitely supported `f`. -/
def toLP (f : Lat → ℚ) (hf : FinSupp f) : LP :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite f hf)

@[simp] lemma coeff_toLP (f : Lat → ℚ) (hf : FinSupp f) (x : Lat) :
    (toLP f hf).coeff x = f x := rfl

lemma toLP_congr {f g : Lat → ℚ} (h : f = g) (hf : FinSupp f) (hg : FinSupp g) :
    toLP f hf = toLP g hg := by subst h; rfl

lemma toLP_add {f g : Lat → ℚ} (hf : FinSupp f) (hg : FinSupp g) (h : FinSupp (f + g)) :
    toLP (f + g) h = toLP f hf + toLP g hg := by
  apply AddMonoidAlgebra.coeff_injective; ext x; rfl

lemma toLP_diff (v : Lat) {f : Lat → ℚ} (hf : FinSupp f) (h : FinSupp (diff v f)) :
    toLP (diff v f) h = (1 - zz v) * toLP f hf := by
  apply AddMonoidAlgebra.coeff_injective
  ext x
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, zz,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_toLP, coeff_toLP, coeff_toLP,
    neg_add_eq_sub]
  rfl

lemma one_sub_zz_ne_zero {v : Lat} (hv : v ≠ 0) : (1 : LP) - zz v ≠ 0 := by
  intro h
  have := congrArg (fun p : LP => p.coeff 0) h
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, zz,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  rw [if_neg hv] at this
  norm_num at this

/-! ## Lattice-sum valuations -/

open Classical in
/-- The lattice sum `f ↦ φ(∑ₓ f x · z^x)` as a difference-operator valuation. -/
def latVal {F : Type*} [Field F] (φ : LP →+* F) (hφ : ∀ v : Lat, v ≠ 0 → φ (1 - zz v) ≠ 0) :
    DiffVal Lat ℚ F where
  good := FinSupp
  T f := if h : FinSupp f then φ (toLP f h) else 0
  ε v := φ (zz v)
  ok v := v ≠ 0
  good_zero := finSupp_zero
  good_add := FinSupp.add
  good_neg := FinSupp.neg
  good_diff v hf := hf.diff v
  T_add hf hg := by rw [dif_pos (hf.add hg), dif_pos hf, dif_pos hg, toLP_add hf hg, map_add]
  T_diff v hf := by rw [dif_pos (hf.diff v), dif_pos hf, toLP_diff v hf, map_mul, map_sub, map_one]
  ok_den hv := by rw [← map_one φ, ← map_sub]; exact hφ _ hv

section LatVal

variable {F : Type*} [Field F] (φ : LP →+* F) (hφ : ∀ v : Lat, v ≠ 0 → φ (1 - zz v) ≠ 0)

lemma latVal_T {f : Lat → ℚ} (hf : FinSupp f) : (latVal φ hφ).T f = φ (toLP f hf) := dif_pos hf

lemma latVal_ε (v : Lat) : (latVal φ hφ).ε v = φ (zz v) := rfl

/-- The lattice-sum valuation computed with a given list of difference operators. -/
lemma latVal_eq {f : Lat → ℚ} (l : List Lat) (hl : ∀ v ∈ l, v ≠ 0) (hf : FinSupp (diffs l f)) :
    (latVal φ hφ).val f = φ (toLP (diffs l f) hf) / (latVal φ hφ).den l := by
  rw [(latVal φ hφ).val_eq l hl hf, latVal_T]

end LatVal

/-- `f` is admissible if some product of nonzero difference operators makes it finitely
supported (admissibility for every `latVal φ`). -/
def Admissible (f : Lat → ℚ) : Prop := ∃ l : List Lat, (∀ v ∈ l, v ≠ 0) ∧ FinSupp (diffs l f)

lemma algebraMap_ne_zero {p : LP} (hp : p ≠ 0) : algebraMap LP K p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective LP K)).mpr hp

/-- The rational generating function `S(f) ∈ ℚ(z₁, z₂)` of an admissible `f : ℤ² → ℚ`. -/
def genFun : DiffVal Lat ℚ K :=
  latVal (algebraMap LP K) fun _ hv => algebraMap_ne_zero (one_sub_zz_ne_zero hv)

end Brion2D
