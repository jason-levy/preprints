import Brion2D.Imports

/-!
# Rational generating functions of functions on `ℤ²`

We work in the ring `LP = ℚ[ℤ²]` of Laurent polynomials in two variables and its fraction
field `K`. Write `z^m` for the monomial of `m ∈ ℤ²`.

For `f : ℤ² → ℚ` and `v ∈ ℤ²`, the difference operator `diff v f x = f x - f (x - v)`
corresponds to multiplication by `1 - z^v`. We call `f` *admissible* if some finite product of
difference operators `diffs l f` (with all `v ∈ l` nonzero) has finite support, and then define
the generating function

`genFun f = (∑ₓ (diffs l f) x · z^x) / ∏_{v ∈ l} (1 - z^v) ∈ K`.

This is independent of `l`, and `genFun` is additive. For a finitely supported `f` it is just
`∑ₓ f x · z^x`, and it vanishes on any `f` that is invariant under a nonzero translation (e.g. the
indicator function of a lattice line, of a rational half-plane, or of the whole plane). This is
the algebraic form of Lawrence–Khovanskii–Pukhlikov's valuation `S` in dimension 2.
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

/-- The difference operator `f ↦ f - f(· - v)`, i.e. multiplication by `1 - z^v`. -/
def diff (v : Lat) (f : Lat → ℚ) : Lat → ℚ := fun x => f x - f (x - v)

/-- Iterated difference operators. -/
def diffs (l : List Lat) (f : Lat → ℚ) : Lat → ℚ := l.foldr diff f

section Diff

variable (v w : Lat) (f g : Lat → ℚ)

lemma diff_comm : diff v (diff w f) = diff w (diff v f) := by
  funext x
  simp only [diff]
  rw [show x - v - w = x - w - v by abel]
  ring

lemma diff_add : diff v (f + g) = diff v f + diff v g := by
  funext x; simp only [diff, Pi.add_apply]; ring

lemma diff_neg : diff v (-f) = -diff v f := by
  funext x; simp only [diff, Pi.neg_apply]; ring

lemma diff_zero : diff v (0 : Lat → ℚ) = 0 := by
  funext x; simp [diff]

@[simp] lemma diffs_nil : diffs [] f = f := rfl

@[simp] lemma diffs_cons (l : List Lat) : diffs (v :: l) f = diff v (diffs l f) := rfl

lemma diffs_append (l₁ l₂ : List Lat) : diffs (l₁ ++ l₂) f = diffs l₁ (diffs l₂ f) := by
  simp [diffs, List.foldr_append]

lemma diffs_diff (l : List Lat) : diffs l (diff v f) = diff v (diffs l f) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [diffs_cons, ih, diff_comm, diffs_cons]

lemma diffs_comm (l l' : List Lat) : diffs l (diffs l' f) = diffs l' (diffs l f) := by
  induction l' with
  | nil => rfl
  | cons w l' ih => rw [diffs_cons, diffs_diff, ih, diffs_cons]

lemma diffs_add (l : List Lat) : diffs l (f + g) = diffs l f + diffs l g := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [diffs_cons, ih, diff_add, diffs_cons, diffs_cons]

lemma diffs_neg (l : List Lat) : diffs l (-f) = -diffs l f := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [diffs_cons, ih, diff_neg, diffs_cons]

lemma diffs_zero (l : List Lat) : diffs l (0 : Lat → ℚ) = 0 := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [diffs_cons, ih, diff_zero]

end Diff

/-! ## Finitely supported functions and Laurent polynomials -/

/-- `f` has finite support. -/
def FinSupp (f : Lat → ℚ) : Prop := (Function.support f).Finite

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

lemma FinSupp.diffs (l : List Lat) {f : Lat → ℚ} (hf : FinSupp f) : FinSupp (diffs l f) := by
  induction l with
  | nil => exact hf
  | cons w l ih => exact ih.diff w

/-- The Laurent polynomial `∑ₓ f x · z^x` of a finitely supported `f`. -/
def toLP (f : Lat → ℚ) (hf : FinSupp f) : LP :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite f hf)

@[simp] lemma coeff_toLP (f : Lat → ℚ) (hf : FinSupp f) (x : Lat) :
    (toLP f hf).coeff x = f x := rfl

lemma toLP_congr {f g : Lat → ℚ} (h : f = g) (hf : FinSupp f) (hg : FinSupp g) :
    toLP f hf = toLP g hg := by subst h; rfl

lemma toLP_zero (h : FinSupp (0 : Lat → ℚ)) : toLP 0 h = 0 := by
  apply AddMonoidAlgebra.coeff_injective; ext x; rfl

lemma toLP_add {f g : Lat → ℚ} (hf : FinSupp f) (hg : FinSupp g) (h : FinSupp (f + g)) :
    toLP (f + g) h = toLP f hf + toLP g hg := by
  apply AddMonoidAlgebra.coeff_injective; ext x; rfl

lemma toLP_neg {f : Lat → ℚ} (hf : FinSupp f) (h : FinSupp (-f)) :
    toLP (-f) h = -toLP f hf := by
  apply AddMonoidAlgebra.coeff_injective; ext x; rfl

lemma toLP_diff (v : Lat) {f : Lat → ℚ} (hf : FinSupp f) (h : FinSupp (diff v f)) :
    toLP (diff v f) h = (1 - zz v) * toLP f hf := by
  apply AddMonoidAlgebra.coeff_injective
  ext x
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, zz,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_toLP, coeff_toLP, coeff_toLP,
    neg_add_eq_sub]
  rfl

/-- The denominator `∏_{v ∈ l} (1 - z^v)`. -/
def den (l : List Lat) : LP := (l.map fun v => 1 - zz v).prod

lemma toLP_diffs (l : List Lat) {f : Lat → ℚ} (hf : FinSupp f) (h : FinSupp (diffs l f)) :
    toLP (diffs l f) h = den l * toLP f hf := by
  induction l with
  | nil => simp [den]
  | cons w l ih =>
    rw [toLP_congr (diffs_cons w f l) h ((hf.diffs l).diff w),
      toLP_diff w (hf.diffs l), ih (hf.diffs l)]
    simp [den, mul_assoc]

lemma one_sub_zz_ne_zero {v : Lat} (hv : v ≠ 0) : (1 : LP) - zz v ≠ 0 := by
  intro h
  have := congrArg (fun p : LP => p.coeff 0) h
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, zz,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  rw [if_neg hv] at this
  norm_num at this

lemma den_ne_zero {l : List Lat} (hl : ∀ v ∈ l, v ≠ 0) : den l ≠ 0 := by
  apply List.prod_ne_zero
  simp only [List.mem_map, not_exists, not_and]
  intro v hv h
  exact one_sub_zz_ne_zero (hl v hv) h

/-! ## The generating function -/

/-- `f` is admissible if some product of nonzero difference operators makes it finitely
supported. -/
def Admissible (f : Lat → ℚ) : Prop :=
  ∃ l : List Lat, (∀ v ∈ l, v ≠ 0) ∧ FinSupp (diffs l f)

open Classical in
/-- The rational generating function `S(f) ∈ ℚ(z₁, z₂)` of an admissible `f : ℤ² → ℚ`
(and `0` for non-admissible `f`). -/
def genFun (f : Lat → ℚ) : K :=
  if h : Admissible f then
    algebraMap LP K (toLP (diffs h.choose f) h.choose_spec.2) /
      algebraMap LP K (den h.choose)
  else 0

lemma algebraMap_ne_zero {p : LP} (hp : p ≠ 0) : algebraMap LP K p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective LP K)).mpr hp

/-- The generating function can be computed with any admissible choice of difference
operators. -/
theorem genFun_eq {f : Lat → ℚ} (l : List Lat) (hl : ∀ v ∈ l, v ≠ 0) (hf : FinSupp (diffs l f)) :
    genFun f = algebraMap LP K (toLP (diffs l f) hf) / algebraMap LP K (den l) := by
  have h : Admissible f := ⟨l, hl, hf⟩
  rw [genFun, dif_pos h]
  set l' := h.choose
  have hl' : ∀ v ∈ l', v ≠ 0 := h.choose_spec.1
  have hf' : FinSupp (diffs l' f) := h.choose_spec.2
  rw [div_eq_div_iff (algebraMap_ne_zero (den_ne_zero hl')) (algebraMap_ne_zero (den_ne_zero hl)),
    ← map_mul, ← map_mul]
  congr 1
  have e1 := toLP_diffs l hf' (hf'.diffs l)
  have e2 := toLP_diffs l' hf (hf.diffs l')
  rw [toLP_congr (diffs_comm f l l') (hf'.diffs l) (hf.diffs l')] at e1
  rw [mul_comm, ← e1, e2, mul_comm]

lemma genFun_of_finSupp {f : Lat → ℚ} (hf : FinSupp f) :
    genFun f = algebraMap LP K (toLP f hf) := by
  rw [genFun_eq [] (by simp) hf]
  simp [den]

lemma Admissible.of_finSupp {f : Lat → ℚ} (hf : FinSupp f) : Admissible f :=
  ⟨[], by simp, hf⟩

lemma admissible_zero : Admissible (0 : Lat → ℚ) := .of_finSupp finSupp_zero

lemma genFun_zero : genFun (0 : Lat → ℚ) = 0 := by
  rw [genFun_of_finSupp finSupp_zero, toLP_zero, map_zero]

lemma Admissible.add {f g : Lat → ℚ} (hf : Admissible f) (hg : Admissible g) :
    Admissible (f + g) := by
  obtain ⟨l, hl, hfl⟩ := hf
  obtain ⟨l', hl', hgl⟩ := hg
  refine ⟨l ++ l', fun v hv => ?_, ?_⟩
  · rcases List.mem_append.mp hv with h | h
    exacts [hl v h, hl' v h]
  · rw [diffs_add, diffs_append, diffs_append, diffs_comm f l l']
    exact (hfl.diffs l').add (hgl.diffs l)

lemma Admissible.neg {f : Lat → ℚ} (hf : Admissible f) : Admissible (-f) := by
  obtain ⟨l, hl, hfl⟩ := hf
  exact ⟨l, hl, by rw [diffs_neg]; exact hfl.neg⟩

lemma genFun_add {f g : Lat → ℚ} (hf : Admissible f) (hg : Admissible g) :
    genFun (f + g) = genFun f + genFun g := by
  obtain ⟨l, hl, hfl⟩ := hf
  obtain ⟨l', hl', hgl⟩ := hg
  have hL : ∀ v ∈ l ++ l', v ≠ 0 := fun v hv => by
    rcases List.mem_append.mp hv with h | h
    exacts [hl v h, hl' v h]
  have hf2 : FinSupp (diffs (l ++ l') f) := by
    rw [diffs_append, diffs_comm f l l']; exact hfl.diffs l'
  have hg2 : FinSupp (diffs (l ++ l') g) := by
    rw [diffs_append]; exact hgl.diffs l
  have hfg : FinSupp (diffs (l ++ l') (f + g)) := by
    rw [diffs_add]; exact hf2.add hg2
  rw [genFun_eq _ hL hfg, genFun_eq _ hL hf2, genFun_eq _ hL hg2,
    toLP_congr (diffs_add f g _) hfg (hf2.add hg2), toLP_add hf2 hg2, map_add, add_div]

lemma genFun_neg {f : Lat → ℚ} (hf : Admissible f) : genFun (-f) = -genFun f := by
  obtain ⟨l, hl, hfl⟩ := hf
  have h2 : FinSupp (diffs l (-f)) := by rw [diffs_neg]; exact hfl.neg
  rw [genFun_eq _ hl h2, genFun_eq _ hl hfl, toLP_congr (diffs_neg f l) h2 hfl.neg,
    toLP_neg hfl, map_neg, neg_div]

lemma genFun_sub {f g : Lat → ℚ} (hf : Admissible f) (hg : Admissible g) :
    genFun (f - g) = genFun f - genFun g := by
  rw [sub_eq_add_neg, genFun_add hf hg.neg, genFun_neg hg, sub_eq_add_neg]

lemma admissible_sum {ι : Type*} (s : Finset ι) (f : ι → Lat → ℚ)
    (h : ∀ i ∈ s, Admissible (f i)) : Admissible (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using admissible_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma genFun_sum {ι : Type*} (s : Finset ι) (f : ι → Lat → ℚ)
    (h : ∀ i ∈ s, Admissible (f i)) : genFun (∑ i ∈ s, f i) = ∑ i ∈ s, genFun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using genFun_zero
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, Admissible (f i) := fun i hi => h i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, genFun_add (h a (mem_insert_self a s))
      (admissible_sum s f h'), ih h']

/-- A function invariant under a nonzero translation has generating function `0`. -/
lemma genFun_eq_zero_of_invariant {f : Lat → ℚ} {v : Lat} (hv : v ≠ 0) (h : diff v f = 0) :
    genFun f = 0 := by
  have h2 : FinSupp (diffs [v] f) := by
    rw [diffs_cons, diffs_nil, h]; exact finSupp_zero
  rw [genFun_eq [v] (by simpa using hv) h2,
    toLP_congr (show diffs [v] f = 0 from h) h2 finSupp_zero, toLP_zero, map_zero, zero_div]

lemma Admissible.of_invariant {f : Lat → ℚ} {v : Lat} (hv : v ≠ 0) (h : diff v f = 0) :
    Admissible f :=
  ⟨[v], by simpa using hv, by rw [diffs_cons, diffs_nil, h]; exact finSupp_zero⟩

end Brion2D
