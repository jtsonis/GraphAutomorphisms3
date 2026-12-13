import PerronFrobenius.Subinvariant

/-!
# Perron-root lower bounds from walks

Let `A` be a nonnegative integer matrix, read as a directed multigraph, and let `R` be a set of
*root* vertices with nonnegative values `p`. Take a finite family `W` of walks through non-root
vertices. Each walk is weighted at its last vertex `x` by `T x = ∑_{t ∈ R} A x t * p t`, the value
carried by the arcs from `x` into the roots.

The vector `walkVec` is `p` on the roots. At a non-root vertex `v` it is the sum of
`μ^(-|σ|) T(last σ)` over the distinct suffixes `σ` of walks of `W` that start at `v`. It satisfies
`μ u ≤ A u` at every non-root vertex (`walkVec_le_mulVec`), so only the inequalities at the roots
remain to be checked. These are a small "excursion matrix" problem
(`le_perronRoot_of_walks`).
-/

open Matrix Finset

namespace Walks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- All nonempty suffixes of the walks in `W`. -/
def suffixes (W : Finset (List ι)) : Finset (List ι) :=
  (W.biUnion fun w => w.tails.toFinset).filter (· ≠ [])

/-- The value carried by the arcs from `x` into the roots. -/
def rootVal (A : Matrix ι ι ℕ) (R : Finset ι) (p : ι → ℝ) (x : ι) : ℝ :=
  ∑ t ∈ R, (A x t : ℝ) * p t

/-- The weight of a suffix: `μ^(-|σ|)` times the root value at its last vertex. -/
noncomputable def term (A : Matrix ι ι ℕ) (R : Finset ι) (p : ι → ℝ) (μ : ℝ) (σ : List ι) : ℝ :=
  match σ.getLast? with
  | none => 0
  | some x => μ⁻¹ ^ σ.length * rootVal A R p x

/-- The test vector built from a family of walks. -/
noncomputable def walkVec (A : Matrix ι ι ℕ) (R : Finset ι) (p : ι → ℝ) (μ : ℝ)
    (W : Finset (List ι)) (v : ι) : ℝ :=
  if v ∈ R then p v else ∑ σ ∈ (suffixes W).filter (fun σ => σ.head? = some v), term A R p μ σ

variable {A : Matrix ι ι ℕ} {R : Finset ι} {p : ι → ℝ} {μ : ℝ} {W : Finset (List ι)}

lemma mem_suffixes {σ : List ι} : σ ∈ suffixes W ↔ σ ≠ [] ∧ ∃ w ∈ W, σ <:+ w := by
  simp [suffixes, List.mem_tails, and_comm]

lemma rootVal_nonneg (hp : ∀ t ∈ R, 0 ≤ p t) (x : ι) : 0 ≤ rootVal A R p x :=
  sum_nonneg fun t ht => mul_nonneg (Nat.cast_nonneg _) (hp t ht)

lemma term_nonneg (hp : ∀ t ∈ R, 0 ≤ p t) (hμ : 0 < μ) (σ : List ι) : 0 ≤ term A R p μ σ := by
  unfold term
  split
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hμ.le) _) (rootVal_nonneg hp _)

lemma walkVec_nonneg (hp : ∀ t ∈ R, 0 ≤ p t) (hμ : 0 < μ) (v : ι) :
    0 ≤ walkVec A R p μ W v := by
  unfold walkVec
  split_ifs with hv
  · exact hp v hv
  · exact sum_nonneg fun σ _ => term_nonneg hp hμ σ

lemma term_cons_cons (hμ : 0 < μ) (a b : ι) (l : List ι) :
    μ * term A R p μ (a :: b :: l) = term A R p μ (b :: l) := by
  simp only [term, List.getLast?_cons_cons, List.length_cons]
  cases h : (b :: l).getLast? with
  | none => simp at h
  | some x =>
    simp only
    rw [pow_succ]
    field_simp

lemma term_singleton (hμ : 0 < μ) (a : ι) : μ * term A R p μ [a] = rootVal A R p a := by
  simp [term]; field_simp

/-- Suffixes of the walks are closed under dropping the first vertex. -/
lemma tail_mem_suffixes {a b : ι} {l : List ι} (h : a :: b :: l ∈ suffixes W) :
    b :: l ∈ suffixes W := by
  rw [mem_suffixes] at h ⊢
  obtain ⟨-, w, hw, hs⟩ := h
  exact ⟨List.cons_ne_nil _ _, w, hw, (List.suffix_cons a (b :: l)).trans hs⟩

lemma isChain_of_mem_suffixes (hW : ∀ w ∈ W, w.IsChain fun a b => 0 < A a b) {σ : List ι}
    (h : σ ∈ suffixes W) : σ.IsChain fun a b => 0 < A a b := by
  rw [mem_suffixes] at h
  obtain ⟨-, w, hw, ⟨t, rfl⟩⟩ := h
  exact (hW _ hw).right_of_append

lemma not_mem_of_mem_suffixes (hR : ∀ w ∈ W, ∀ x ∈ w, x ∉ R) {σ : List ι}
    (h : σ ∈ suffixes W) : ∀ x ∈ σ, x ∉ R := by
  rw [mem_suffixes] at h
  obtain ⟨-, w, hw, hs⟩ := h
  exact fun x hx => hR w hw x (hs.subset hx)

/-- **The walk vector is subinvariant off the roots.** -/
theorem walkVec_le_mulVec (hμ : 0 < μ) (hp : ∀ t ∈ R, 0 ≤ p t)
    (hW : ∀ w ∈ W, w.IsChain fun a b => 0 < A a b) (hR : ∀ w ∈ W, ∀ x ∈ w, x ∉ R)
    {v : ι} (hv : v ∉ R) :
    μ * walkVec A R p μ W v ≤ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ walkVec A R p μ W) v := by
  set u := walkVec A R p μ W
  set Sv := (suffixes W).filter (fun σ => σ.head? = some v)
  have hu : u v = ∑ σ ∈ Sv, term A R p μ σ := by simp [u, walkVec, hv, Sv]
  -- split the suffixes at `v` into `[v]` and the longer ones
  have hsplit : ∀ σ ∈ Sv, μ * term A R p μ σ =
      (if σ = [v] then rootVal A R p v else 0) + term A R p μ σ.tail := by
    intro σ hσ
    simp only [Sv, mem_filter] at hσ
    obtain ⟨hσS, hhead⟩ := hσ
    match σ, hhead with
    | [a], h =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      simp [term]; field_simp
    | a :: b :: l, h =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      simp [term_cons_cons hμ]
  have hlhs : μ * u v ≤ rootVal A R p v + ∑ σ ∈ Sv.filter (fun σ => σ.tail ≠ []),
      term A R p μ σ.tail := by
    have h1 : ∑ σ ∈ Sv, (if σ = [v] then rootVal A R p v else 0) ≤ rootVal A R p v := by
      rw [sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact rootVal_nonneg hp v
    have h2 : ∑ σ ∈ Sv, term A R p μ σ.tail ≤
        ∑ σ ∈ Sv.filter (fun σ => σ.tail ≠ []), term A R p μ σ.tail := by
      have h0 : ∑ σ ∈ Sv.filter (fun σ => ¬σ.tail ≠ []), term A R p μ σ.tail = 0 :=
        sum_eq_zero fun σ hσ => by
          simp only [mem_filter, ne_eq, not_not] at hσ
          simp [hσ.2, term]
      have := Finset.sum_filter_add_sum_filter_not Sv (fun σ => σ.tail ≠ [])
        (fun σ => term A R p μ σ.tail)
      linarith
    calc μ * u v = ∑ σ ∈ Sv, μ * term A R p μ σ := by rw [hu, mul_sum]
      _ = ∑ σ ∈ Sv, ((if σ = [v] then rootVal A R p v else 0) + term A R p μ σ.tail) :=
          sum_congr rfl hsplit
      _ = _ := sum_add_distrib
      _ ≤ _ := add_le_add h1 h2
  -- regroup the longer suffixes by their second vertex
  have hfib : ∑ σ ∈ Sv.filter (fun σ => σ.tail ≠ []), term A R p μ σ.tail ≤
      ∑ w ∈ univ.filter (fun w => w ∉ R), (A v w : ℝ) * u w := by
    rw [← sum_fiberwise_of_maps_to (g := fun σ => σ.tail.headD v)
      (t := univ.filter (fun w => w ∉ R))]
    · refine Finset.sum_le_sum fun w hw => ?_
      simp only [mem_filter, mem_univ, true_and] at hw
      set F := (Sv.filter fun σ => σ.tail ≠ []).filter fun σ => σ.tail.headD v = w
      by_cases hF : F = ∅
      · rw [hF, sum_empty]
        exact mul_nonneg (Nat.cast_nonneg _) (walkVec_nonneg hp hμ w)
      obtain ⟨σ₀, hσ₀⟩ := nonempty_iff_ne_empty.mpr hF
      -- an arc `v → w` exists
      have harc : 1 ≤ A v w := by
        simp only [F, Sv, mem_filter] at hσ₀
        obtain ⟨⟨⟨hS, hh⟩, ht⟩, hw'⟩ := hσ₀
        rcases σ₀ with _ | ⟨a, _ | ⟨b, l⟩⟩
        · simp at hh
        · simp at ht
        · simp only [List.head?_cons, Option.some.injEq] at hh
          simp only [List.tail_cons, List.headD_cons] at hw'
          subst hh hw'
          exact (List.isChain_cons_cons.mp (isChain_of_mem_suffixes hW hS)).1
      have huw : u w = ∑ σ ∈ (suffixes W).filter (fun σ => σ.head? = some w),
          term A R p μ σ := by simp [u, walkVec, hw]
      calc ∑ σ ∈ F, term A R p μ σ.tail
          = ∑ σ ∈ F.image List.tail, term A R p μ σ := by
            rw [sum_image]
            intro σ₁ h₁ σ₂ h₂ heq
            simp only [F, Sv, coe_filter, mem_filter] at h₁ h₂
            obtain ⟨⟨⟨-, hh₁⟩, -⟩, -⟩ := h₁
            obtain ⟨⟨⟨-, hh₂⟩, -⟩, -⟩ := h₂
            rcases σ₁ with _ | ⟨a, l₁⟩
            · simp at hh₁
            rcases σ₂ with _ | ⟨b, l₂⟩
            · simp at hh₂
            simp only [List.head?_cons, Option.some.injEq] at hh₁ hh₂
            simp only [List.tail_cons] at heq
            rw [hh₁, hh₂, heq]
        _ ≤ u w := by
            rw [huw]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun σ _ _ => term_nonneg hp hμ σ
            intro σ' hσ'
            simp only [mem_image, F, Sv, mem_filter] at hσ'
            obtain ⟨σ, ⟨⟨⟨hS, hh⟩, ht⟩, hw'⟩, rfl⟩ := hσ'
            rcases σ with _ | ⟨a, _ | ⟨b, l⟩⟩
            · simp at hh
            · simp at ht
            · simp only [List.tail_cons, List.headD_cons] at hw' ⊢
              subst hw'
              exact mem_filter.mpr ⟨tail_mem_suffixes hS, rfl⟩
        _ ≤ (A v w : ℝ) * u w := by
            have := walkVec_nonneg (A := A) (W := W) hp hμ w
            have h1 : (1 : ℝ) ≤ A v w := by exact_mod_cast harc
            nlinarith
    · intro σ hσ
      simp only [Sv, mem_filter] at hσ
      obtain ⟨⟨hS, hh⟩, ht⟩ := hσ
      simp only [mem_filter, mem_univ, true_and]
      rcases σ with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp at hh
      · simp at ht
      · simp only [List.tail_cons, List.headD_cons]
        exact not_mem_of_mem_suffixes hR hS b (by simp)
  -- the matrix side
  have hrhs : ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ u) v =
      rootVal A R p v + ∑ w ∈ univ.filter (fun w => w ∉ R), (A v w : ℝ) * u w := by
    simp only [mulVec, dotProduct, map_apply]
    rw [← sum_filter_add_sum_filter_not univ (fun w => w ∈ R)]
    congr 1
    rw [rootVal]
    refine sum_congr (by ext; simp) fun t ht => ?_
    have : t ∈ R := by simpa using ht
    simp [u, walkVec, this]
  rw [hrhs]
  linarith

/-- **Perron-root lower bound from walks.** If the walk vector is also subinvariant at the roots
and some root value is positive, then `μ ≤ perronRoot A`. -/
theorem le_perronRoot_of_walks [Nonempty ι] (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hμ : 0 < μ) (hp : ∀ t ∈ R, 0 ≤ p t) (t₀ : ι) (ht₀ : t₀ ∈ R) (hpt₀ : 0 < p t₀)
    (hW : ∀ w ∈ W, w.IsChain fun a b => 0 < A a b) (hR : ∀ w ∈ W, ∀ x ∈ w, x ∉ R)
    (hroot : ∀ r ∈ R, μ * p r ≤ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ walkVec A R p μ W) r) :
    μ ≤ perronRoot A hA := by
  refine le_perronRoot_of_le_mulVec A hA (walkVec A R p μ W) μ (walkVec_nonneg hp hμ) t₀
    (by simp [walkVec, ht₀, hpt₀]) fun i => ?_
  by_cases hi : i ∈ R
  · have := hroot i hi
    simpa [walkVec, hi] using this
  · exact walkVec_le_mulVec hμ hp hW hR hi

/-! ### Short walks -/

section Short

variable {α : Type*} {r : α → α → Prop}

lemma getLast?_cons_of_ne_nil {a : α} {l : List α} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  rcases l with _ | ⟨b, l⟩
  · exact absurd rfl h
  · simp [List.getLast?_cons_cons]

/-- Every walk can be shortened to a walk without repeated vertices, with the same first and last
vertex, using only its vertices. -/
theorem exists_nodup_isChain (w : List α) (h : w.IsChain r) : ∃ w' : List α, w'.Nodup ∧
    w'.IsChain r ∧ w'.head? = w.head? ∧ w'.getLast? = w.getLast? ∧ w' ⊆ w := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, w.length ≤ n := ⟨_, le_rfl⟩
  induction n generalizing w with
  | zero =>
    rw [Nat.le_zero, List.length_eq_zero_iff] at hn
    subst hn
    exact ⟨[], List.nodup_nil, List.isChain_nil, rfl, rfl, List.Subset.refl _⟩
  | succ n ih =>
    rcases w with _ | ⟨a, t⟩
    · exact ⟨[], List.nodup_nil, List.isChain_nil, rfl, rfl, List.Subset.refl _⟩
    by_cases ha : a ∈ t
    · obtain ⟨l₁, l₃, rfl⟩ := List.append_of_mem ha
      have hc : (a :: l₃).IsChain r := by
        have ht : (l₁ ++ a :: l₃).IsChain r := h.tail
        exact ht.right_of_append
      obtain ⟨w', h1, h2, h3, h4, h5⟩ := ih (a :: l₃) hc (by simp at hn ⊢; omega)
      refine ⟨w', h1, h2, by simpa using h3, ?_, fun x hx => ?_⟩
      · rw [h4]
        simp [List.getLast?_cons, List.getLast?_append]
      · have := h5 hx
        simp only [List.mem_cons, List.mem_append] at this ⊢
        tauto
    · rcases t with _ | ⟨b, t⟩
      · exact ⟨[a], List.nodup_singleton a, List.isChain_singleton a, rfl, rfl,
          List.Subset.refl _⟩
      · obtain ⟨w', h1, h2, h3, h4, h5⟩ := ih (b :: t) h.tail (by simp at hn ⊢; omega)
        have hw' : w' ≠ [] := by rintro rfl; simp at h3
        refine ⟨a :: w', List.nodup_cons.mpr ⟨fun hm => ha (h5 hm), h1⟩, ?_, rfl, ?_, ?_⟩
        · rcases w' with _ | ⟨c, w'⟩
          · exact absurd rfl hw'
          · simp only [List.head?_cons, Option.some.injEq] at h3
            subst h3
            exact List.IsChain.cons_cons (List.isChain_cons_cons.mp h).1 h2
        · rw [getLast?_cons_of_ne_nil hw', h4]
          simp [List.getLast?_cons]
        · exact List.cons_subset_cons a h5

end Short

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A walk through non-root vertices, starting at `a` and ending at a vertex `x` with `P x`. -/
def GoodWalk (A : Matrix ι ι ℕ) (R : Finset ι) (P : ι → Prop) (a : ι) (w : List ι) : Prop :=
  w.head? = some a ∧ (w.IsChain fun a b => 0 < A a b) ∧ (∀ x ∈ w, x ∉ R) ∧
    ∃ x, w.getLast? = some x ∧ P x

/-- A good walk can be taken of length at most the number of non-root vertices. -/
theorem exists_short_goodWalk {A : Matrix ι ι ℕ} {R : Finset ι} {P : ι → Prop} {a : ι}
    {w : List ι} (hw : GoodWalk A R P a w) :
    ∃ w', GoodWalk A R P a w' ∧ w'.length ≤ (univ.filter fun x => x ∉ R).card := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  obtain ⟨w', n1, n2, n3, n4, n5⟩ := exists_nodup_isChain w h2
  refine ⟨w', ⟨n3.trans h1, n2, fun x hx => h3 x (n5 hx), n4 ▸ h4⟩, ?_⟩
  rw [← List.toFinset_card_of_nodup n1]
  refine card_le_card fun x hx => ?_
  simp only [List.mem_toFinset] at hx
  simpa using h3 x (n5 hx)

/-- From a non-root vertex `a` that reaches the roots, a good walk leads to a vertex with an arc
into the roots. -/
theorem exists_goodWalk_of_reach {A : Matrix ι ι ℕ} {R : Finset ι} {a t : ι} (ha : a ∉ R)
    (ht : t ∈ R) (h : Relation.TransGen (fun a b => 0 < A a b) a t) :
    ∃ w, GoodWalk A R (fun x => ∃ r ∈ R, 0 < A x r) a w := by
  have key : ∀ t', Relation.TransGen (fun a b => 0 < A a b) a t' →
      (t' ∉ R ∧ ∃ w : List ι, w.head? = some a ∧ (w.IsChain fun a b => 0 < A a b) ∧
        (∀ x ∈ w, x ∉ R) ∧ w.getLast? = some t') ∨
      ∃ w, GoodWalk A R (fun x => ∃ r ∈ R, 0 < A x r) a w := by
    intro t' h'
    induction h' with
    | @single b hab =>
      by_cases hb : b ∈ R
      · exact Or.inr ⟨[a], rfl, List.isChain_singleton a, by simpa using ha, a, rfl, b, hb, hab⟩
      · exact Or.inl ⟨hb, [a, b], rfl, List.IsChain.cons_cons hab (List.isChain_singleton b),
          by simp [ha, hb], rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨hb, w, h1, h2, h3, h4⟩ | hdone
      · by_cases hc : c ∈ R
        · exact Or.inr ⟨w, h1, h2, h3, b, h4, c, hc, hbc⟩
        · refine Or.inl ⟨hc, w ++ [c], ?_, ?_, ?_, by simp⟩
          · have : w ≠ [] := by rintro rfl; simp at h1
            rw [List.head?_append_of_ne_nil _ this, h1]
          · rw [List.isChain_append]
            refine ⟨h2, List.isChain_singleton c, fun x hx y hy => ?_⟩
            rw [h4] at hx
            simp only [Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx hy; exact hbc
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact h3 x hx
            · exact hc
      · exact Or.inr hdone
  rcases key t h with ⟨hnt, -⟩ | hdone
  · exact absurd ht hnt
  · exact hdone

/-- From a root `o` with no arc to the root `s`, every route to `s` leaves `o` along an arc to a
non-root vertex and then follows a good walk to a vertex with an arc to `s`. -/
theorem exists_goodWalk_from_root {A : Matrix ι ι ℕ} {R : Finset ι} {o s : ι} (hs : s ∈ R)
    (hos : o ≠ s) (hR : ∀ r ∈ R, 0 < A o r → r = o)
    (hroots : ∀ x ∉ R, ∀ r ∈ R, 0 < A x r → r = o ∨ r = s)
    (h : Relation.TransGen (fun a b => 0 < A a b) o s) :
    ∃ u, u ∉ R ∧ 0 < A o u ∧ ∃ w, GoodWalk A R (fun x => 0 < A x s) u w := by
  have key : ∀ t', Relation.TransGen (fun a b => 0 < A a b) o t' →
      t' = o ∨ (t' ∉ R ∧ ∃ u, u ∉ R ∧ 0 < A o u ∧ ∃ w : List ι, w.head? = some u ∧
        (w.IsChain fun a b => 0 < A a b) ∧ (∀ x ∈ w, x ∉ R) ∧ w.getLast? = some t') ∨
      ∃ u, u ∉ R ∧ 0 < A o u ∧ ∃ w, GoodWalk A R (fun x => 0 < A x s) u w := by
    intro t' h'
    induction h' with
    | @single b hab =>
      by_cases hb : b ∈ R
      · exact Or.inl (hR b hb hab)
      · exact Or.inr (Or.inl ⟨hb, b, hb, hab, [b], rfl, List.isChain_singleton b,
          by simpa using hb, rfl⟩)
    | @tail b c _ hbc ih =>
      rcases ih with rfl | ⟨hb, u, hu, hou, w, h1, h2, h3, h4⟩ | hdone
      · by_cases hc : c ∈ R
        · exact Or.inl (hR c hc hbc)
        · exact Or.inr (Or.inl ⟨hc, c, hc, hbc, [c], rfl, List.isChain_singleton c,
            by simpa using hc, rfl⟩)
      · by_cases hc : c ∈ R
        · rcases hroots b hb c hc hbc with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨u, hu, hou, w, h1, h2, h3, b, h4, hbc⟩)
        · refine Or.inr (Or.inl ⟨hc, u, hu, hou, w ++ [c], ?_, ?_, ?_, by simp⟩)
          · have : w ≠ [] := by rintro rfl; simp at h1
            rw [List.head?_append_of_ne_nil _ this, h1]
          · rw [List.isChain_append]
            refine ⟨h2, List.isChain_singleton c, fun x hx y hy => ?_⟩
            rw [h4] at hx
            simp only [Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx hy; exact hbc
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact h3 x hx
            · exact hc
      · exact Or.inr (Or.inr hdone)
  rcases key s h with h1 | ⟨h2, -⟩ | h3
  · exact absurd h1.symm hos
  · exact absurd hs h2
  · exact h3

end Walks
