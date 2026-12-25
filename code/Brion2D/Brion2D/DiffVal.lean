import Brion2D.Imports

/-!
# Valuations defined by difference operators

All four valuations in this project (lattice-point generating functions in `ℚ(z₁, z₂)` and in
`KK`, exponential integrals in `ℝ`, and formal exponential integrals in `KK`) are instances of
one construction.

Let `G` be an abelian group acting on functions `f : G → R` by translation, and write
`Δ_v f = f - f(· - v)`. A `DiffVal` consists of a class of *good* functions, closed under sums,
negation and `Δ_v`, an additive functional `T` on good functions with values in a field `F`, and
a character-like `ε : G → F` with `T(Δ_v f) = (1 - ε(v)) T(f)`; the *allowed* directions are
those with `ε(v) ≠ 1`. A function is *admissible* if `Δ_{v₁} ⋯ Δ_{v_k} f` is good for some allowed
`v₁, …, v_k`, and then

`val f = T(Δ_{v₁} ⋯ Δ_{v_k} f) / ∏ⱼ (1 - ε(vⱼ))`,

which does not depend on the choice of the `vⱼ` (`DiffVal.val_eq`). The valuation is additive on
admissible functions, extends `T`, and vanishes on functions invariant under an allowed
translation (`DiffVal.val_eq_zero_of_invariant`). Brion's theorem in every setting is then
`DiffVal.val_brion`: an indicator identity `[P] = ∑ [Cᵢ] - ∑ [Hᵢ] + 1` with each `Hᵢ`
invariant under an allowed translation gives `val [P] = ∑ val [Cᵢ]`.
-/

open Finset

noncomputable section

namespace Brion2D

/-! ## Difference operators -/

section Diff

variable {G : Type*} [AddCommGroup G] {R : Type*} [AddCommGroup R]

/-- The difference operator `f ↦ f - f(· - v)`. -/
def diff (v : G) (f : G → R) : G → R := fun x => f x - f (x - v)

/-- Iterated difference operators. -/
def diffs (l : List G) (f : G → R) : G → R := l.foldr diff f

variable (v w : G) (f g : G → R)

lemma diff_comm : diff v (diff w f) = diff w (diff v f) := by
  funext x
  simp only [diff]
  rw [show x - v - w = x - w - v by abel]
  abel

lemma diff_add : diff v (f + g) = diff v f + diff v g := by
  funext x; simp only [diff, Pi.add_apply]; abel

lemma diff_neg : diff v (-f) = -diff v f := by
  funext x; simp only [diff, Pi.neg_apply]; abel

lemma diff_const (c : R) : diff v (fun _ : G => c) = 0 := by
  funext x; simp [diff]

@[simp] lemma diffs_nil : diffs [] f = f := rfl

@[simp] lemma diffs_cons (l : List G) : diffs (v :: l) f = diff v (diffs l f) := rfl

lemma diffs_append (l₁ l₂ : List G) : diffs (l₁ ++ l₂) f = diffs l₁ (diffs l₂ f) := by
  simp [diffs, List.foldr_append]

lemma diffs_diff (l : List G) : diffs l (diff v f) = diff v (diffs l f) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [diffs_cons, ih, diff_comm, diffs_cons]

lemma diffs_comm (l l' : List G) : diffs l (diffs l' f) = diffs l' (diffs l f) := by
  induction l' with
  | nil => rfl
  | cons w l' ih => rw [diffs_cons, diffs_diff, ih, diffs_cons]

lemma diffs_add (l : List G) : diffs l (f + g) = diffs l f + diffs l g := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [diffs_cons, ih, diff_add, diffs_cons, diffs_cons]

lemma diffs_neg (l : List G) : diffs l (-f) = -diffs l f := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [diffs_cons, ih, diff_neg, diffs_cons]

end Diff

/-! ## The box lemma -/

/-- Applying `1 - z^q` and then `1 - z^p` to the indicator of a "quadrant" `{α ≥ 0, β ≥ 0}`,
where translation by `q` lowers `α` by `c₁` and fixes `β` and translation by `p` fixes `α` and
lowers `β` by `c₂`, gives the indicator of the half-open box `{0 ≤ α < c₁, 0 ≤ β < c₂}`. -/
lemma diff_diff_quadrant {G : Type*} [AddCommGroup G] {R : Type*} [CommRing R]
    {S : Type*} [Field S] [LinearOrder S] [IsStrictOrderedRing S]
    {α β : G → S} {p q : G} {c₁ c₂ : S} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hαq : ∀ x, α (x - q) = α x - c₁) (hβq : ∀ x, β (x - q) = β x)
    (hαp : ∀ x, α (x - p) = α x) (hβp : ∀ x, β (x - p) = β x - c₂)
    (f g : G → R) (hf : ∀ x, f x = if 0 ≤ α x ∧ 0 ≤ β x then 1 else 0)
    (hg : ∀ x, g x = if (0 ≤ α x ∧ α x < c₁) ∧ (0 ≤ β x ∧ β x < c₂) then 1 else 0) :
    diff p (diff q f) = g := by
  have hI : ∀ a c : S, 0 < c → (if 0 ≤ a then (1 : R) else 0) - (if 0 ≤ a - c then 1 else 0) =
      (if 0 ≤ a then 1 else 0) * (if a < c then 1 else 0) := by
    intro a c hc
    by_cases h1 : 0 ≤ a
    · by_cases h2 : 0 ≤ a - c
      · rw [if_pos h1, if_pos h2, if_neg (by linarith)]; simp
      · rw [if_pos h1, if_neg h2, if_pos (by linarith)]; simp
    · rw [if_neg h1, if_neg (by linarith)]; simp
  have hM : ∀ (A B : Prop) [Decidable A] [Decidable B],
      (if A ∧ B then (1 : R) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
    intro A B _ _
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  funext x
  simp only [diff, hf, hg]
  rw [hαq (x - p), hβq (x - p), hαp, hβp, hαq, hβq]
  generalize α x = a
  generalize β x = b
  simp only [hM]
  calc _ = ((if 0 ≤ a then (1 : R) else 0) - (if 0 ≤ a - c₁ then 1 else 0)) *
        ((if 0 ≤ b then (1 : R) else 0) - (if 0 ≤ b - c₂ then 1 else 0)) := by ring
    _ = _ := by rw [hI a c₁ hc₁, hI b c₂ hc₂]

/-! ## Difference-operator valuations -/

/-- The data of a valuation defined by difference operators (see the module docstring). -/
structure DiffVal (G R F : Type*) [AddCommGroup G] [CommRing R] [Field F] where
  /-- The functions on which `T` is defined directly. -/
  good : (G → R) → Prop
  /-- The base functional. -/
  T : (G → R) → F
  /-- The eigenvalue of translation: `T(f(· - v)) = ε(v) T(f)`. -/
  ε : G → F
  /-- The allowed directions. -/
  ok : G → Prop
  good_zero : good 0
  good_add : ∀ {f g}, good f → good g → good (f + g)
  good_neg : ∀ {f}, good f → good (-f)
  good_diff : ∀ {f} (v : G), good f → good (diff v f)
  T_add : ∀ {f g}, good f → good g → T (f + g) = T f + T g
  T_diff : ∀ {f} (v : G), good f → T (diff v f) = (1 - ε v) * T f
  ok_den : ∀ {v}, ok v → 1 - ε v ≠ 0

namespace DiffVal

variable {G R F : Type*} [AddCommGroup G] [CommRing R] [Field F] (V : DiffVal G R F)
variable {f g : G → R}

lemma T_zero : V.T 0 = 0 := by
  have := V.T_add V.good_zero V.good_zero
  rw [add_zero] at this
  exact left_eq_add.mp this

lemma T_neg (hf : V.good f) : V.T (-f) = -V.T f := by
  have := V.T_add hf (V.good_neg hf)
  rw [add_neg_cancel, T_zero] at this
  linear_combination -this

lemma good_diffs (l : List G) (hf : V.good f) : V.good (diffs l f) := by
  induction l with
  | nil => exact hf
  | cons w l ih => exact V.good_diff w ih

/-- The denominator `∏_{v ∈ l} (1 - ε(v))`. -/
def den (l : List G) : F := (l.map fun v => 1 - V.ε v).prod

@[simp] lemma den_nil : V.den [] = 1 := rfl

@[simp] lemma den_cons (v : G) (l : List G) : V.den (v :: l) = (1 - V.ε v) * V.den l := rfl

lemma T_diffs (l : List G) (hf : V.good f) : V.T (diffs l f) = V.den l * V.T f := by
  induction l with
  | nil => simp
  | cons w l ih => rw [diffs_cons, V.T_diff w (V.good_diffs l hf), ih, den_cons, mul_assoc]

lemma den_ne_zero {l : List G} (hl : ∀ v ∈ l, V.ok v) : V.den l ≠ 0 := by
  apply List.prod_ne_zero
  simp only [List.mem_map, not_exists, not_and]
  intro v hv h
  exact V.ok_den (hl v hv) h

lemma ok_single {a : G} (ha : V.ok a) : ∀ v ∈ [a], V.ok v := by
  intro v hv
  rw [List.mem_singleton.mp hv]; exact ha

lemma ok_pair {a b : G} (ha : V.ok a) (hb : V.ok b) : ∀ v ∈ [a, b], V.ok v := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> assumption

/-- `f` is admissible if some product of allowed difference operators makes it good. -/
def Adm (f : G → R) : Prop := ∃ l : List G, (∀ v ∈ l, V.ok v) ∧ V.good (diffs l f)

open Classical in
/-- The valuation of an admissible function (`0` otherwise). -/
def val (f : G → R) : F :=
  if h : V.Adm f then V.T (diffs h.choose f) / V.den h.choose else 0

/-- The valuation can be computed with any admissible choice of difference operators. -/
theorem val_eq (l : List G) (hl : ∀ v ∈ l, V.ok v) (hf : V.good (diffs l f)) :
    V.val f = V.T (diffs l f) / V.den l := by
  have h : V.Adm f := ⟨l, hl, hf⟩
  rw [val, dif_pos h]
  obtain ⟨hl', hf'⟩ := h.choose_spec
  rw [div_eq_div_iff (V.den_ne_zero hl') (V.den_ne_zero hl)]
  have e1 := V.T_diffs l hf'
  have e2 := V.T_diffs h.choose hf
  rw [diffs_comm f l h.choose] at e1
  rw [mul_comm, ← e1, e2, mul_comm]

lemma val_of_good (hf : V.good f) : V.val f = V.T f := by
  rw [V.val_eq [] (by simp) hf]; simp

lemma adm_of_good (hf : V.good f) : V.Adm f := ⟨[], by simp, hf⟩

lemma adm_add (hf : V.Adm f) (hg : V.Adm g) : V.Adm (f + g) := by
  obtain ⟨l, hl, hfl⟩ := hf
  obtain ⟨l', hl', hgl⟩ := hg
  refine ⟨l ++ l', fun v hv => ?_, ?_⟩
  · rcases List.mem_append.mp hv with h | h
    exacts [hl v h, hl' v h]
  · rw [diffs_add, diffs_append, diffs_append, diffs_comm f l l']
    exact V.good_add (V.good_diffs l' hfl) (V.good_diffs l hgl)

lemma adm_neg (hf : V.Adm f) : V.Adm (-f) := by
  obtain ⟨l, hl, hfl⟩ := hf
  exact ⟨l, hl, by rw [diffs_neg]; exact V.good_neg hfl⟩

lemma adm_sub (hf : V.Adm f) (hg : V.Adm g) : V.Adm (f - g) := by
  rw [sub_eq_add_neg]; exact V.adm_add hf (V.adm_neg hg)

lemma adm_sum {ι : Type*} (s : Finset ι) (f : ι → G → R) (h : ∀ i ∈ s, V.Adm (f i)) :
    V.Adm (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.adm_of_good V.good_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact V.adm_add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma adm_of_invariant {v : G} (hv : V.ok v) (h : diff v f = 0) : V.Adm f :=
  ⟨[v], by simpa using hv, by rw [diffs_cons, diffs_nil, h]; exact V.good_zero⟩

lemma val_add (hf : V.Adm f) (hg : V.Adm g) : V.val (f + g) = V.val f + V.val g := by
  obtain ⟨l, hl, hfl⟩ := hf
  obtain ⟨l', hl', hgl⟩ := hg
  have hL : ∀ v ∈ l ++ l', V.ok v := fun v hv => by
    rcases List.mem_append.mp hv with h | h
    exacts [hl v h, hl' v h]
  have hf2 : V.good (diffs (l ++ l') f) := by
    rw [diffs_append, diffs_comm f l l']; exact V.good_diffs l' hfl
  have hg2 : V.good (diffs (l ++ l') g) := by rw [diffs_append]; exact V.good_diffs l hgl
  rw [V.val_eq _ hL (by rw [diffs_add]; exact V.good_add hf2 hg2), V.val_eq _ hL hf2,
    V.val_eq _ hL hg2, diffs_add, V.T_add hf2 hg2, add_div]

lemma val_neg (hf : V.Adm f) : V.val (-f) = -V.val f := by
  obtain ⟨l, hl, hfl⟩ := hf
  rw [V.val_eq _ hl (by rw [diffs_neg]; exact V.good_neg hfl), V.val_eq _ hl hfl, diffs_neg,
    V.T_neg hfl, neg_div]

lemma val_sub (hf : V.Adm f) (hg : V.Adm g) : V.val (f - g) = V.val f - V.val g := by
  rw [sub_eq_add_neg, V.val_add hf (V.adm_neg hg), V.val_neg hg, sub_eq_add_neg]

lemma val_sum {ι : Type*} (s : Finset ι) (f : ι → G → R) (h : ∀ i ∈ s, V.Adm (f i)) :
    V.val (∑ i ∈ s, f i) = ∑ i ∈ s, V.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V.val_of_good V.good_zero, T_zero]
  | insert a s ha ih =>
    have h' : ∀ i ∈ s, V.Adm (f i) := fun i hi => h i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, V.val_add (h a (mem_insert_self a s)) (V.adm_sum s f h'),
      ih h']

/-- A function invariant under an allowed translation has valuation `0`. -/
lemma val_eq_zero_of_invariant {v : G} (hv : V.ok v) (h : diff v f = 0) : V.val f = 0 := by
  rw [V.val_eq [v] (by simpa using hv) (by rw [diffs_cons, diffs_nil, h]; exact V.good_zero),
    diffs_cons, diffs_nil, h, T_zero, zero_div]

/-- **Abstract Brion theorem.** If `[P] = ∑ᵢ [Cᵢ] - ∑ᵢ [Hᵢ] + 1` with each `Cᵢ` admissible and
each `Hᵢ` invariant under an allowed translation, and some translation is allowed, then
`val [P] = ∑ᵢ val [Cᵢ]`. -/
theorem val_brion {ι : Type*} [Fintype ι] {fP : G → R} {C H : ι → G → R}
    (hP : fP = (∑ i, C i - ∑ i, H i) + fun _ => 1) (hC : ∀ i, V.Adm (C i))
    (hH : ∀ i, ∃ v, V.ok v ∧ diff v (H i) = 0) {v₀ : G} (h₀ : V.ok v₀) :
    V.val fP = ∑ i, V.val (C i) := by
  have hH' : ∀ i, V.Adm (H i) := fun i => by
    obtain ⟨v, hv, h⟩ := hH i; exact V.adm_of_invariant hv h
  have hCs := V.adm_sum univ C fun i _ => hC i
  have hHs := V.adm_sum univ H fun i _ => hH' i
  rw [hP, V.val_add (V.adm_sub hCs hHs) (V.adm_of_invariant h₀ (diff_const v₀ 1)),
    V.val_sub hCs hHs, V.val_sum _ _ fun i _ => hC i, V.val_sum _ _ fun i _ => hH' i,
    V.val_eq_zero_of_invariant h₀ (diff_const v₀ 1)]
  have : ∀ i, V.val (H i) = 0 := fun i => by
    obtain ⟨v, hv, h⟩ := hH i; exact V.val_eq_zero_of_invariant hv h
  simp [this]

end DiffVal

end Brion2D
