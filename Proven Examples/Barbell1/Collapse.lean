import «Proven Examples».Barbell2

open Matrix TrainTrack

/-!
# `barbell1`: the lower bound when the vertex map sends both vertices to the same vertex

`barbell1 n = barbellGraph n 1`: `n` loops `Aᵢ` at `0` (= `false`), `n` loops `Bᵢ` at `1`
(= `true`), one stem `S` from `0` to `1`. `stretch1 n` is the root `> 1` of
`x^(2n+1) - x^(2n) - x² - 1` (`Barbell.stretch1_spec`).

## Proof

Let `f` send both vertices to `c`, let `M` be its transition matrix, `λ` its Perron root and
`μ = stretch1 n`. The *near* loops are the `n` loops at `c`, the *far* loops the `n` others.

Every image is a reduced closed path at `c`. Hence:

* it crosses the stem an even number of times, so `M[e,S] > 0` implies `M[e,S] ≥ 2`
  (`two_le_of_pos`); let `X` be the set of these rows;
* an image without stem letters only crosses near loops (`mem_nearSet`);
* an image with stem letters crosses a far loop: after crossing the stem the only other letter at
  `!c` is the stem backwards, which cancels (`stems_of_noFar`, `exists_far`);
* `|X| ≥ n`: the far loops are `n` independent cycles, the chain map is onto `H₁`, and only the
  rows in `X` cross far loops (rank count, `card_stemRows`).

If `M[S,S] > 0` then `M[S,S] ≥ 2` and `λ ≥ 2 > μ`. Otherwise `S ∉ X`, and the rest is about an
abstract matrix with these properties.

* **`n ≥ 3`** (`le_perronRoot_of_ball`). Let `ball D` be the vertices within distance `D` of `S`.
  A layer-by-layer count (`card_filter_ball`) shows that `ball D` contains at least `D + 1 - n`
  rows of `X` for `D ≤ 2n - 1`: otherwise every layer is a single vertex, all `n + 1` rows outside
  `X` lie in the ball, and each of them is followed in the next layer by a near loop, which gives
  `n + 1` near loops. The walk test vector with root `S` and one shortest walk to each row of `X`
  then has value `≥ 2 ∑_{j<n} μ^-(n+j)` at the root, and `μ ≤ 2 ∑_{j<n} μ^-(n+j)` amounts to
  `2μⁿ ≥ μ² + 3` (`stretch1_le_sum`), true for `n ≥ 3`.
* **`n = 2`** (`le_perronRoot_two`). The count above is too weak, but the graph has only five
  edges, and one of two explicit test vectors works (`le_perronRoot_V2`, `le_perronRoot_V4`),
  using `μ³ ≤ 2μ + 1` and `μ⁴ ≤ 2μ + 3` (`μ ≈ 1.5701`).
-/

namespace Barbell.B1Collapse

/-! ## Paths in `barbell1` -/

section Paths

variable {n : ℕ}

/-- The loops at the vertex `c`. -/
def near (c : Bool) : (barbellGraph n 1).E → Bool
  | Sum.inl l => l.isRight == c
  | Sum.inr _ => false

/-- The loops away from the vertex `c`. -/
def isFar (c : Bool) : (barbellGraph n 1).E → Bool
  | Sum.inl l => l.isRight != c
  | Sum.inr _ => false

/-- The `n` loops at `c`. -/
def nearSet (n : ℕ) (c : Bool) : Finset (barbellGraph n 1).E :=
  Finset.univ.filter fun e => near c e = true

/-- The `n` loops away from `c`. -/
def farSet (n : ℕ) (c : Bool) : Finset (barbellGraph n 1).E :=
  Finset.univ.filter fun e => isFar c e = true

@[simp] lemma near_inl (c : Bool) (l : Fin n ⊕ Fin n) :
    near c (Sum.inl l : (barbellGraph n 1).E) = (l.isRight == c) := rfl
@[simp] lemma near_inr (c : Bool) (j : Fin 1) :
    near (n := n) c (Sum.inr j : (barbellGraph n 1).E) = false := rfl
@[simp] lemma isFar_inl (c : Bool) (l : Fin n ⊕ Fin n) :
    isFar c (Sum.inl l : (barbellGraph n 1).E) = (l.isRight != c) := rfl
@[simp] lemma isFar_inr (c : Bool) (j : Fin 1) :
    isFar (n := n) c (Sum.inr j : (barbellGraph n 1).E) = false := rfl

lemma inl_mem_nearSet {c : Bool} {x : Fin n ⊕ Fin n} :
    (Sum.inl x : (barbellGraph n 1).E) ∈ nearSet n c ↔ x.isRight = c := by
  simp [nearSet]

/-- `barbell1 n` has `2n + 1` edges. -/
lemma card_E : Fintype.card (barbellGraph n 1).E = 2 * n + 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]; ring

lemma card_nearSet (c : Bool) : (nearSet n c).card = n := by
  have : nearSet n c = Finset.univ.image
      fun i : Fin n => (Sum.inl (if c then Sum.inr i else Sum.inl i) : (barbellGraph n 1).E) := by
    ext e; rcases e with (i | i) | j <;> cases c <;> simp [nearSet, near]
  rw [this, Finset.card_image_of_injective _ (fun i j h => by cases c <;> simpa using h)]
  simp

lemma card_farSet (c : Bool) : (farSet n c).card = n := by
  have : farSet n c = Finset.univ.image
      fun i : Fin n => (Sum.inl (if c then Sum.inl i else Sum.inr i) : (barbellGraph n 1).E) := by
    ext e; rcases e with (i | i) | j <;> cases c <;> simp [farSet, isFar]
  rw [this, Finset.card_image_of_injective _ (fun i j h => by cases c <;> simpa using h)]
  simp

lemma S_not_mem_nearSet (c : Bool) : (S 0 : (barbellGraph n 1).E) ∉ nearSet n c := by
  simp only [nearSet, Finset.mem_filter, Finset.mem_univ, true_and, near_inr]
  decide

lemma eq_S (j : Fin 1) : (Sum.inr j : (barbellGraph n 1).E) = S 0 := by
  rw [Subsingleton.elim j 0]

/-- With one stem, the stem letters of a path are the letters on `S 0`. -/
lemma stems_eq (l : List (barbellGraph n 1).Letter) :
    stems l = l.countP (fun a => a.1 = S 0) := by
  unfold stems
  refine List.countP_congr fun a _ => ?_
  rcases a with ⟨x | j, b⟩
  · simp
  · simp [Subsingleton.elim j 0]

/-- A reduced path from `c` without letters on the loops away from `c` crosses the stem at most
once, at its end: after crossing to `!c` the only possible letter is the stem backwards. -/
lemma stems_of_noFar {c : Bool} : ∀ {w : Bool} {l : List (barbellGraph n 1).Letter},
    (barbellGraph n 1).IsPath c w l → FreeGroup.IsReduced l →
    (∀ a ∈ l, ∀ x, a.1 = Sum.inl x → x.isRight = c) → stems l = if w = c then 0 else 1
  | w, [], hp, _, _ => by simp at hp; simp [hp, stems]
  | w, a :: l, hp, hr, hfar => by
    obtain ⟨hs, hp'⟩ := hp
    rcases a with ⟨x | j, b⟩
    · have hx := hfar (Sum.inl x, b) (by simp) x rfl
      rw [finish_inl, hx] at hp'
      have ih := stems_of_noFar hp' hr.of_cons fun a ha => hfar a (by simp [ha])
      unfold stems at ih ⊢
      simpa [List.countP_cons] using ih
    · rw [start_inr] at hs
      rw [finish_inr] at hp'
      match l, hp', hr with
      | [], hp', _ =>
        simp only [Graph.isPath_nil] at hp'
        subst hp'
        subst hs
        cases b <;> simp [stems]
      | (Sum.inl y, b') :: l', hp', hr =>
          exfalso
          have := hfar (Sum.inl y, b') (by simp) y rfl
          obtain ⟨hs', -⟩ := hp'
          rw [start_inl] at hs'
          rw [hs', ← hs] at this
          cases b <;> simp at this
      | (Sum.inr j', b') :: l', hp', hr =>
          exfalso
          obtain ⟨hs', -⟩ := hp'
          rw [start_inr] at hs'
          have h1 := (FreeGroup.isReduced_cons_cons.mp hr).1
          simp only [Subsingleton.elim j j', forall_const] at h1
          subst h1
          cases b <;> simp at hs'

/-- If both vertices go to one vertex, every image is a closed path at it. -/
lemma closed_of_collapse (f : GraphMap (barbellGraph n 1)) (hφ : f.vmap false = f.vmap true)
    (e : (barbellGraph n 1).E) :
    (barbellGraph n 1).IsPath (f.vmap false) (f.vmap false) (f.emap e) := by
  have hv : ∀ b, f.vmap b = f.vmap false := fun b => by cases b <;> simp [hφ]
  have := f.isPath e
  rwa [hv, hv (Graph.tgt _ e)] at this

variable {f : GraphMap (barbellGraph n 1)} {c : Bool}

lemma stems_emap (e : (barbellGraph n 1).E) : stems (f.emap e) = f.transitionMatrix e (S 0) :=
  stems_eq _

/-- A closed path at `c` crosses the stem an even number of times. -/
lemma two_le_of_pos (hc : ∀ e, (barbellGraph n 1).IsPath c c (f.emap e))
    {e : (barbellGraph n 1).E} (he : 0 < f.transitionMatrix e (S 0)) :
    2 ≤ f.transitionMatrix e (S 0) := by
  have h := stems_parity (hc e)
  simp only [ite_true] at h
  rw [stems_emap] at h
  omega

/-- An image without stem letters only crosses loops at `c`. -/
lemma mem_nearSet (hc : ∀ e, (barbellGraph n 1).IsPath c c (f.emap e))
    {e t : (barbellGraph n 1).E} (he : f.transitionMatrix e (S 0) = 0)
    (ht : 0 < f.transitionMatrix e t) : t ∈ nearSet n c := by
  obtain ⟨a, ha, hat⟩ := List.countP_pos_iff.mp ht
  have hat' : a.1 = t := by simpa using hat
  have hst : stems (f.emap e) = 0 := by rw [stems_emap]; exact he
  obtain ⟨x | j, b⟩ := a
  · simp only at hat'
    subst hat'
    by_contra hx
    have hne : (barbellGraph n 1).start (Sum.inl x, b) ≠ c := by
      rw [start_inl]; exact fun h => hx (inl_mem_nearSet.mpr h)
    have := stems_pos_of_mem (hc e) _ ha hne
    omega
  · have : 0 < stems (f.emap e) := List.countP_pos_iff.mpr ⟨_, ha, rfl⟩
    omega

/-- An image with stem letters crosses a loop away from `c`. -/
lemma exists_far (hc : ∀ e, (barbellGraph n 1).IsPath c c (f.emap e))
    {e : (barbellGraph n 1).E} (he : 0 < f.transitionMatrix e (S 0)) :
    ∃ t, t ≠ S 0 ∧ t ∉ nearSet n c ∧ 0 < f.transitionMatrix e t := by
  by_contra hno
  push Not at hno
  have hfar : ∀ a ∈ f.emap e, ∀ x, a.1 = Sum.inl x → x.isRight = c := by
    intro a ha x hax
    by_contra hx
    have h1 : (Sum.inl x : (barbellGraph n 1).E) ∉ nearSet n c := fun h => hx (inl_mem_nearSet.mp h)
    have h2 : 0 < f.transitionMatrix e (Sum.inl x) :=
      List.countP_pos_iff.mpr ⟨a, ha, by simpa using hax⟩
    exact absurd (hno _ (by simp) h1) (not_le.mpr h2)
  have := stems_of_noFar (hc e) (f.isReduced e) hfar
  rw [stems_emap] at this
  simp at this
  omega

lemma not_mem_nearSet_of_far {t : (barbellGraph n 1).E} (ht : t ∈ farSet n c) :
    t ∉ nearSet n c := by
  rcases t with x | j
  · simp only [farSet, Finset.mem_filter, Finset.mem_univ, true_and, isFar_inl, bne_iff_ne,
      ne_eq] at ht
    exact fun h => ht (inl_mem_nearSet.mp h)
  · simp [farSet] at ht

/-- The signed count of a letter with no occurrence is zero. -/
lemma signedMatrix_eq_zero {e t : (barbellGraph n 1).E} (h : f.transitionMatrix e t = 0) :
    f.signedMatrix e t = 0 := by
  have := ((barbellGraph n 1).signedVec_bound (f.emap e) t).1
  change (f.emap e).countP (fun a => a.1 = t) = 0 at h
  rw [h, Nat.cast_zero] at this
  exact abs_nonpos_iff.mp this

/-- **Rank count.** For a homotopy equivalence collapsing both vertices to `c`, the images of at
least `n` edges contain a stem letter. The map is onto `H₁`; the loops away from `c` are `n`
independent cycles, and only images with stem letters cross them. -/
lemma card_stemRows (hf : f.IsHomotopyEquiv) (hc : ∀ e, (barbellGraph n 1).IsPath c c (f.emap e)) :
    n ≤ (Finset.univ.filter fun e => 0 < f.transitionMatrix e (S 0)).card := by
  classical
  set X := Finset.univ.filter fun e => 0 < f.transitionMatrix e (S 0) with hX
  set K : Finset (barbellGraph n 1).E := farSet n c with hKdef
  have hK : K.card = n := card_farSet c
  let v : (barbellGraph n 1).E → ((barbellGraph n 1).E → ℚ) :=
    fun e j => if j ∈ K then (f.signedMatrix e j : ℚ) else 0
  have hv0 : ∀ e ∉ X, v e = 0 := by
    intro e he
    have hst : f.transitionMatrix e (S 0) = 0 := by simpa [X] using he
    funext j
    simp only [v, Pi.zero_apply]
    split_ifs with hj
    · rw [signedMatrix_eq_zero, Int.cast_zero]
      by_contra h
      exact not_mem_nearSet_of_far hj (mem_nearSet hc hst (Nat.pos_of_ne_zero h))
    · rfl
  have hspan : ∀ k ∈ K, (Pi.single k (1 : ℚ) : (barbellGraph n 1).E → ℚ) ∈
      Submodule.span ℚ ((X.image v : Finset _) : Set ((barbellGraph n 1).E → ℚ)) := by
    intro k hk
    obtain ⟨x, rfl⟩ : ∃ x, k = Sum.inl x := by
      rcases k with x | j
      · exact ⟨x, rfl⟩
      · simp [K, farSet] at hk
    set l : List (barbellGraph n 1).Letter := [(Sum.inl x, true)]
    have hl : (barbellGraph n 1).IsPath x.isRight x.isRight l :=
      ⟨start_inl x true, finish_inl x true⟩
    have hlk : ∀ j, (barbellGraph n 1).signedVec l j = if j = Sum.inl x then 1 else 0 := by
      intro j
      simp [l, Graph.signedVec, Pi.single_apply]
    have hcyc : (barbellGraph n 1).signedVec l ∈ (barbellGraph n 1).cycles := by
      change (barbellGraph n 1).boundary _ = 0
      rw [Graph.boundary_signedVec hl, sub_self]
    obtain ⟨z, -, hz⟩ := (f.cycles_bijOn hf).surjOn hcyc
    have hz' : z ᵥ* f.signedMatrix = (barbellGraph n 1).signedVec l := hz
    have key : ∑ e ∈ X, (z e : ℚ) • v e = Pi.single (Sum.inl x) 1 := by
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_subset (Finset.subset_univ X) (f := fun e => ((z e : ℚ) • v e) j)
        (fun e _ he => by simp only; rw [hv0 e he, smul_zero, Pi.zero_apply])]
      simp only [Pi.smul_apply, smul_eq_mul, v]
      split_ifs with hj
      · have h := congrFun hz' j
        simp only [Matrix.vecMul, dotProduct] at h
        rw [hlk j] at h
        have h' : ((∑ e, z e * f.signedMatrix e j : ℤ) : ℚ) =
            ((if j = Sum.inl x then 1 else 0 : ℤ) : ℚ) := by rw [h]
        push_cast at h'
        rw [h', Pi.single_apply]
      · have hjk : j ≠ Sum.inl x := fun h => hj (h ▸ hk)
        simp [hjk]
    rw [← key]
    exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _
      (Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨e, he, rfl⟩))
  have hli : LinearIndependent ℚ
      (fun k : K => (Pi.single (k : (barbellGraph n 1).E) (1 : ℚ) :
        (barbellGraph n 1).E → ℚ)) := by
    have := (Pi.basisFun ℚ (barbellGraph n 1).E).linearIndependent.comp
      (Subtype.val : K → (barbellGraph n 1).E) Subtype.val_injective
    simpa [Function.comp_def] using this
  have h1 := finrank_span_eq_card hli
  have h2 : Submodule.span ℚ (Set.range
      (fun k : K => (Pi.single (k : (barbellGraph n 1).E) (1 : ℚ) :
        (barbellGraph n 1).E → ℚ))) ≤
      Submodule.span ℚ ((X.image v : Finset _) : Set ((barbellGraph n 1).E → ℚ)) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hspan k k.2)
  have h3 := Submodule.finrank_mono h2
  have h4 := finrank_span_finset_le_card (R := ℚ) (X.image v)
  have h5 := Finset.card_image_le (s := X) (f := v)
  rw [h1, Fintype.card_coe, hK] at h3
  exact h3.trans (h4.trans h5)

end Paths

/-! ## Distances from the root -/

/-- Greedy lower bound: if for each `j < m` at least `j + 1` elements of `s` have `ℓ ≤ c + j + 1`,
then `∑_{v ∈ s} g (ℓ v) ≥ ∑_{j < m} g (c + j + 1)` for a decreasing nonnegative `g`. -/
lemma sum_le_sum_of_count {α : Type*} [DecidableEq α] (ℓ : α → ℕ) {g : ℕ → ℝ} (hg : Antitone g)
    (hg0 : ∀ k, 0 ≤ g k) : ∀ (m c : ℕ) (s : Finset α),
    (∀ j < m, j + 1 ≤ (s.filter fun v => ℓ v ≤ c + j + 1).card) →
    ∑ j ∈ Finset.range m, g (c + j + 1) ≤ ∑ v ∈ s, g (ℓ v)
  | 0, c, s, _ => by simpa using Finset.sum_nonneg fun v _ => hg0 (ℓ v)
  | m + 1, c, s, h => by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (show 0 < (s.filter fun v => ℓ v ≤ c + 0 + 1).card by have := h 0 (by omega); omega)
    rw [Finset.mem_filter] at hv
    have ih := sum_le_sum_of_count ℓ hg hg0 m (c + 1) (s.erase v) (fun j hj => by
      have h1 := h (j + 1) (by omega)
      rw [Finset.filter_erase]
      have h2 := Finset.pred_card_le_card_erase
        (s := s.filter fun v => ℓ v ≤ c + (j + 1) + 1) (a := v)
      have : c + 1 + j + 1 = c + (j + 1) + 1 := by ring
      rw [this]; omega)
    rw [Finset.sum_range_succ', ← Finset.add_sum_erase s _ hv.1]
    have h3 : g (c + 0 + 1) ≤ g (ℓ v) := hg (by omega)
    have h4 : ∑ j ∈ Finset.range m, g (c + (j + 1) + 1) =
        ∑ j ∈ Finset.range m, g (c + 1 + j + 1) :=
      Finset.sum_congr rfl fun j _ => by ring_nf
    linarith

section Ball

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ) (s : ι)

/-- The vertices within distance `D` of `s` in the transition graph of `A`. -/
def ball : ℕ → Finset ι
  | 0 => {s}
  | D + 1 => ball D ∪ Finset.univ.filter fun t => ∃ e ∈ ball D, 0 < A e t

variable {A s}

/-- The defining equation of `ball (D + 1)`. -/
lemma ball_succ (D : ℕ) : ball A s (D + 1) =
    ball A s D ∪ Finset.univ.filter fun t => ∃ e ∈ ball A s D, 0 < A e t := rfl

lemma ball_mono_succ (D : ℕ) : ball A s D ⊆ ball A s (D + 1) := Finset.subset_union_left

/-- Balls grow with the radius. -/
lemma ball_mono {i j : ℕ} (h : i ≤ j) : ball A s i ⊆ ball A s j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (ball_mono_succ _)

lemma mem_ball_succ_of {D : ℕ} {e t : ι} (he : e ∈ ball A s D) (h : 0 < A e t) :
    t ∈ ball A s (D + 1) := by
  rw [ball_succ]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, h⟩)

lemma self_mem_ball (D : ℕ) : s ∈ ball A s D :=
  ball_mono (Nat.zero_le D) (Finset.mem_singleton_self s)

/-- A new vertex of `ball (D + 1)` has a predecessor in `ball D`. -/
lemma exists_pred {D : ℕ} {t : ι} (ht : t ∈ ball A s (D + 1)) (ht' : t ∉ ball A s D) :
    ∃ e ∈ ball A s D, 0 < A e t := by
  rw [ball_succ, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact absurd ht ht'
  · exact (Finset.mem_filter.mp ht).2

variable (hT : ∀ a b, Relation.TransGen (fun a b => 0 < A a b) a b)
include hT

/-- If the ball stops growing, it is everything. -/
lemma ball_eq_univ_of {D : ℕ} (h : ball A s (D + 1) = ball A s D) : ball A s D = Finset.univ := by
  have closed : ∀ e t, e ∈ ball A s D → 0 < A e t → t ∈ ball A s D :=
    fun e t he h' => h ▸ mem_ball_succ_of he h'
  refine Finset.eq_univ_of_forall fun t => ?_
  induction hT s t with
  | single h' => exact closed _ _ (self_mem_ball D) h'
  | tail _ hbc ih => exact closed _ _ ih hbc

/-- A ball that is not everything grows. -/
lemma exists_new {D : ℕ} (h : ball A s D ≠ Finset.univ) :
    ∃ t ∈ ball A s (D + 1), t ∉ ball A s D := by
  by_contra hc
  push Not at hc
  exact h (ball_eq_univ_of hT (Finset.Subset.antisymm hc (ball_mono_succ D)))

/-- Each step below a ball that is not everything adds a vertex. -/
lemma card_ball_add {i j : ℕ} (hij : i ≤ j) (hj : ball A s j ≠ Finset.univ) :
    (ball A s i).card + (j - i) ≤ (ball A s j).card := by
  induction hij with
  | refl => simp
  | @step k hik ih =>
    have hk : ball A s k ≠ Finset.univ := fun h => hj (Finset.eq_univ_of_forall fun t =>
      ball_mono_succ k (h ▸ Finset.mem_univ t))
    obtain ⟨t, ht, ht'⟩ := exists_new hT hk
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨ball_mono_succ k, fun h => ht' (h ▸ ht)⟩)
    have := ih hk
    change (ball A s i).card + (k + 1 - i) ≤ (ball A s (k + 1)).card
    omega

/-- A ball of radius `D` that is not everything has at least `D + 1` vertices. -/
lemma card_ball (D : ℕ) (hD : ball A s D ≠ Finset.univ) : D + 1 ≤ (ball A s D).card := by
  have := card_ball_add hT (Nat.zero_le D) hD
  simp [ball] at this
  omega


/-- **The counting claim.** Suppose `A s s = 0`, every row with `A e s = 0` points only into a set
`Nn` of at most `n` vertices, there are `2n + 1` vertices, and at least `n` rows have `A e s > 0`
(the set `X`). Then for `D ≤ 2n - 1` the ball of radius `D` around `s` holds at least `D + 1 - n`
vertices of `X`.

Otherwise the ball has exactly `D + 1` vertices, one per layer, and contains all `n + 1` vertices
outside `X`. The vertex of each layer has an arc to the vertex of the next layer, and if it is
outside `X` that vertex lies in `Nn`; this gives `n + 1` vertices in `Nn`. -/
lemma card_filter_ball {Nn : Finset ι} {n : ℕ} (hcard : Fintype.card ι = 2 * n + 1)
    (hN : Nn.card ≤ n) (hss : A s s = 0) (hY : ∀ e t, A e s = 0 → 0 < A e t → t ∈ Nn)
    (hX : n ≤ (Finset.univ.filter fun e => 0 < A e s).card) {D : ℕ} (hD : D + 1 < 2 * n + 1) :
    D + 1 ≤ ((ball A s D).filter fun e => 0 < A e s).card + n := by
  by_contra hcon
  push Not at hcon
  set Yc : ℕ → Finset ι := fun i => (ball A s i).filter fun e => ¬ 0 < A e s with hYc
  set Nc : ℕ → Finset ι := fun i => (ball A s i).filter fun e => e ∈ Nn with hNc
  have hne : ∀ i ≤ D, ball A s i ≠ Finset.univ := by
    intro i hi h
    have h' : ball A s D = Finset.univ :=
      Finset.eq_univ_of_forall fun t => ball_mono hi (h ▸ Finset.mem_univ t)
    rw [h'] at hcon
    omega
  have hcD := card_ball hT D (hne D le_rfl)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ball A s D) (fun e => 0 < A e s)
  have hXc : (Finset.univ.filter fun e => ¬ 0 < A e s).card ≤ n + 1 := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun e => 0 < A e s)
    rw [Finset.card_univ, hcard] at this
    omega
  have hYD : n + 1 ≤ (Yc D).card := by
    change n + 1 ≤ ((ball A s D).filter fun e => ¬ 0 < A e s).card
    omega
  have hYle : ∀ i, (Yc i).card ≤ n + 1 := fun i =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hXc
  have hballD : (ball A s D).card ≤ D + 1 := by
    have := hYle D
    change ((ball A s D).filter fun e => ¬ 0 < A e s).card ≤ n + 1 at this
    omega
  have hlayer : ∀ i, i < D → (ball A s i).card + 1 = (ball A s (i + 1)).card := by
    intro i hi
    have h1 := card_ball_add hT (show i ≤ D by omega) (hne D le_rfl)
    have h2 := card_ball_add hT (show i + 1 ≤ D by omega) (hne D le_rfl)
    have h3 := card_ball hT i (hne i hi.le)
    have h6 := card_ball hT (i + 1) (hne (i + 1) hi)
    omega
  have hNmono : ∀ i, (Nc i).card ≤ (Nc (i + 1)).card := fun i =>
    Finset.card_le_card (Finset.filter_subset_filter _ (ball_mono_succ i))
  -- the induction along the layers
  have key : ∀ i ≤ D, (Yc i).card ≤ (Nc (i + 1)).card := by
    intro i hi
    induction i with
    | zero =>
      show (Yc 0).card ≤ (Nc 1).card
      obtain ⟨t, ht, ht'⟩ := exists_new hT (hne 0 (Nat.zero_le _))
      obtain ⟨e, he, het⟩ := exists_pred ht ht'
      have he' : e = s := Finset.mem_singleton.mp he
      subst he'
      have htN : t ∈ Nn := hY _ t hss het
      have h1 : (Yc 0).card ≤ 1 := by
        refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
        simp [ball]
      have h2 : 1 ≤ (Nc 1).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, htN⟩⟩
      omega
    | succ i ih =>
      have ih := ih (by omega)
      obtain ⟨a, ha, hins⟩ := Finset.exists_eq_insert_iff.mpr
        ⟨ball_mono_succ (A := A) (s := s) i, hlayer i (by omega)⟩
      by_cases haX : 0 < A a s
      · have hsub : Yc (i + 1) ⊆ Yc i := by
          intro e he
          simp only [hYc, Finset.mem_filter] at he ⊢
          rw [← hins, Finset.mem_insert] at he
          rcases he.1 with rfl | h
          · exact absurd haX he.2
          · exact ⟨h, he.2⟩
        have := Finset.card_le_card hsub
        have := hNmono (i + 1)
        omega
      · obtain ⟨b, hb, hb'⟩ := exists_new hT (hne (i + 1) hi)
        obtain ⟨e, he, heb⟩ := exists_pred hb hb'
        have hea : e = a := by
          rw [← hins, Finset.mem_insert] at he
          rcases he with h | h
          · exact h
          · exact absurd (mem_ball_succ_of h heb) hb'
        subst hea
        have hbN : b ∈ Nn := hY _ b (Nat.eq_zero_of_not_pos haX) heb
        have h1 : Yc (i + 1) ⊆ insert e (Yc i) := by
          intro x hx
          simp only [hYc, Finset.mem_filter] at hx
          rw [← hins, Finset.mem_insert] at hx
          rcases hx.1 with rfl | h
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h, hx.2⟩)
        have h2 : insert b (Nc (i + 1)) ⊆ Nc (i + 1 + 1) := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact Finset.mem_filter.mpr ⟨hb, hbN⟩
          · exact Finset.filter_subset_filter _ (ball_mono_succ _) hx
        have hbn : b ∉ Nc (i + 1) := fun h => hb' (Finset.mem_filter.mp h).1
        have h3 := Finset.card_le_card h1
        have h4 := Finset.card_le_card h2
        rw [Finset.card_insert_of_notMem hbn] at h4
        have h5 := Finset.card_insert_le e (Yc i)
        omega
  have hfin := key D le_rfl
  have hNle : (Nc (D + 1)).card ≤ n :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (by simpa using hN)
  omega

omit hT in
/-- A vertex of `ball D` other than `s` is the end of a walk of length `≤ D` that starts at a
successor of `s` and avoids `s`. -/
lemma exists_walk {D : ℕ} {v : ι} (hv : v ∈ ball A s D) (hvs : v ≠ s) :
    ∃ t, 0 < A s t ∧ ∃ w : List ι, w.head? = some t ∧ w.getLast? = some v ∧
      (w.IsChain fun a b => 0 < A a b) ∧ (∀ x ∈ w, x ≠ s) ∧ w.length ≤ D := by
  induction D generalizing v with
  | zero => exact absurd (Finset.mem_singleton.mp hv) hvs
  | succ D ih =>
    by_cases hv' : v ∈ ball A s D
    · obtain ⟨t, hst, w, h1, h3, h4, h5, h6⟩ := ih hv' hvs
      exact ⟨t, hst, w, h1, h3, h4, h5, by omega⟩
    obtain ⟨e, he, hev⟩ := exists_pred hv hv'
    by_cases hes : e = s
    · subst hes
      exact ⟨v, hev, [v], rfl, rfl, List.isChain_singleton v, by simpa using hvs, by simp⟩
    · obtain ⟨t, hst, w, h1, h3, h4, h5, h6⟩ := ih he hes
      have hw : w ≠ [] := by rintro rfl; simp at h1
      refine ⟨t, hst, w ++ [v], ?_, by simp, ?_, ?_, by simp; omega⟩
      · rw [List.head?_append_of_ne_nil _ hw, h1]
      · rw [List.isChain_append]
        refine ⟨h4, List.isChain_singleton v, fun x hx y hy => ?_⟩
        rw [h3] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy; exact hev
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h5 x hx
        · exact hvs

end Ball

section BallBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℕ} {s : ι}

/-- **The ball bound.** Under the hypotheses of `card_filter_ball`, if moreover every row with
`A e s > 0` has `A e s ≥ 2`, then `μ ≤ perronRoot A` whenever `μ ≤ 2 ∑_{j<n} μ^-(n+j)`.

Test vector: the walk vector with the single root `s` and, for each `v ∈ X`, a shortest walk from
a successor of `s` to `v`. Its value at the root is `≥ ∑_{v ∈ X} 2 μ^(-dist(s, v))`, and the
counting claim places the `j`-th closest vertex of `X` at distance `≤ n + j - 1`. -/
theorem le_perronRoot_of_ball [Nonempty ι] (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    {Nn : Finset ι} {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = 2 * n + 1) (hN : Nn.card ≤ n)
    (hss : A s s = 0) (hY : ∀ e t, A e s = 0 → 0 < A e t → t ∈ Nn)
    (h2 : ∀ e, 0 < A e s → 2 ≤ A e s)
    (hX : n ≤ (Finset.univ.filter fun e => 0 < A e s).card) {μ : ℝ} (hμ : 1 ≤ μ)
    (hμb : μ ≤ 2 * ∑ j ∈ Finset.range n, μ⁻¹ ^ (n + j)) : μ ≤ perronRoot A hA := by
  classical
  have hT := (isIrreducible_nat_iff_transGen A).mp hA
  set X := Finset.univ.filter fun e => 0 < A e s with hXdef
  have hμ0 : 0 < μ := by linarith
  -- every vertex is within distance `2n`
  have hall : ∀ v, v ∈ ball A s (2 * n) := by
    intro v
    by_cases h : ball A s (2 * n) = Finset.univ
    · rw [h]; exact Finset.mem_univ v
    · have h1 := card_ball hT (2 * n) h
      have h2 := Finset.card_le_univ (ball A s (2 * n))
      exact absurd (Finset.eq_univ_of_card _ (by omega)) h
  have hex : ∀ v, ∃ D, v ∈ ball A s D := fun v => ⟨_, hall v⟩
  set ℓ : ι → ℕ := fun v => Nat.find (hex v) with hℓdef
  have hℓ : ∀ v D, v ∈ ball A s D ↔ ℓ v ≤ D := by
    intro v D
    constructor
    · intro h; exact Nat.find_min' (hex v) h
    · intro h; exact ball_mono h (Nat.find_spec (hex v))
  -- a shortest walk to every vertex other than `s`
  have hw : ∀ v : ι, ∃ t : ι, ∃ w : List ι, v ≠ s → (0 < A s t ∧ w.head? = some t ∧
      w.getLast? = some v ∧ (w.IsChain fun a b => 0 < A a b) ∧ (∀ x ∈ w, x ≠ s) ∧
      w.length ≤ ℓ v) := by
    intro v
    by_cases hv : v = s
    · exact ⟨s, [], fun h => absurd hv h⟩
    · obtain ⟨t, hst, w, hw⟩ := exists_walk (Nat.find_spec (hex v)) hv
      exact ⟨t, w, fun _ => ⟨hst, hw⟩⟩
  choose hd wv hwv using hw
  have hXs : ∀ v ∈ X, v ≠ s := by
    intro v hv h; subst h; simp [X, hss] at hv
  have hinj : Set.InjOn wv X := by
    intro v hv v' hv' h
    have h1 := (hwv v (hXs v hv)).2.2.1
    have h2 := (hwv v' (hXs v' hv')).2.2.1
    rw [h] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  set R : Finset ι := {s}
  set p : ι → ℝ := fun _ => 1
  have hp : ∀ t ∈ R, 0 ≤ p t := fun _ _ => zero_le_one
  set W := X.image wv
  have hWc : ∀ w ∈ W, w.IsChain fun a b => 0 < A a b := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact (hwv v (hXs v hv)).2.2.2.1
  have hWR : ∀ w ∈ W, ∀ x ∈ w, x ∉ R := by
    intro w hw x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    simpa [R] using (hwv v (hXs v hv)).2.2.2.2.1 x hx
  refine Walks.le_perronRoot_of_walks hA hμ0 hp s (by simp [R]) (by simp [p]) hWc hWR ?_
  intro r hr
  rw [Finset.mem_singleton.mp hr]
  set u := Walks.walkVec A R p μ W
  have hu0 : ∀ t, 0 ≤ u t := Walks.walkVec_nonneg hp hμ0
  -- each fibre of the walks by their first vertex
  have hfib : ∀ t, ∑ v ∈ X with hd v = t, Walks.term A R p μ (wv v) ≤ (A s t : ℝ) * u t := by
    intro t
    by_cases hne : (X.filter fun v => hd v = t).Nonempty
    · obtain ⟨v0, hv0⟩ := hne
      rw [Finset.mem_filter] at hv0
      have hv0' := hwv v0 (hXs v0 hv0.1)
      have hst : (1 : ℝ) ≤ A s t := by
        have := hv0'.1; rw [hv0.2] at this; exact_mod_cast this
      have htR : t ∉ R := by
        have hmem : t ∈ wv v0 := by
          have := hv0'.2.1; rw [hv0.2] at this; exact List.mem_of_head? this
        simpa [R] using hv0'.2.2.2.2.1 t hmem
      have hsum : ∑ v ∈ X with hd v = t, Walks.term A R p μ (wv v) ≤ u t := by
        rw [← Finset.sum_image (fun v hv v' hv' h =>
          hinj (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv').1 h)]
        refine Walks.sum_term_le_walkVec hp hμ0 htR _ fun σ hσ => ?_
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hσ
        rw [Finset.mem_filter] at hv
        have h' := hwv v (hXs v hv.1)
        refine ⟨Finset.mem_image_of_mem _ hv.1, fun h => by rw [h] at h'; simp at h', ?_⟩
        rw [h'.2.1, hv.2]
      nlinarith [hu0 t]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg _) (hu0 t)
  have hrow : ∑ v ∈ X, Walks.term A R p μ (wv v) ≤ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ u) s := by
    rw [← Finset.sum_fiberwise X hd]
    simp only [mulVec, dotProduct, map_apply]
    exact Finset.sum_le_sum fun t _ => hfib t
  -- each term is at least `2 μ^(-ℓ v)`
  have hterm : ∀ v ∈ X, 2 * μ⁻¹ ^ ℓ v ≤ Walks.term A R p μ (wv v) := by
    intro v hv
    have h' := hwv v (hXs v hv)
    have h1 := Walks.le_term (A := A) hp hμ h'.2.2.1 h'.2.2.2.2.2
    have h3 : Walks.rootVal A R p v = A v s := by simp [Walks.rootVal, R, p]
    rw [h3] at h1
    have h4 : (2 : ℝ) ≤ A v s := by
      exact_mod_cast h2 v (Finset.mem_filter.mp hv).2
    have : 0 ≤ μ⁻¹ ^ ℓ v := by positivity
    nlinarith
  -- the counting claim
  have hσ1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
  have hσ0 : 0 ≤ μ⁻¹ := by positivity
  have hcount := sum_le_sum_of_count ℓ (g := fun k => μ⁻¹ ^ k)
    (fun a b hab => pow_le_pow_of_le_one hσ0 hσ1 hab) (fun k => by positivity) n (n - 1) X
    (fun j hj => by
      have h := card_filter_ball hT hcard hN hss hY hX (D := n + j) (by omega)
      have heq : (ball A s (n + j)).filter (fun e => 0 < A e s) =
          X.filter fun v => ℓ v ≤ n - 1 + j + 1 := by
        ext e
        simp only [Finset.mem_filter, X, Finset.mem_univ, true_and, hℓ]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
      rw [heq] at h
      omega)
  have hidx : ∑ j ∈ Finset.range n, μ⁻¹ ^ (n - 1 + j + 1) =
      ∑ j ∈ Finset.range n, μ⁻¹ ^ (n + j) :=
    Finset.sum_congr rfl fun j _ => by rw [show n - 1 + j + 1 = n + j by omega]
  rw [hidx] at hcount
  have hsum2 : 2 * ∑ v ∈ X, μ⁻¹ ^ ℓ v ≤ ∑ v ∈ X, Walks.term A R p μ (wv v) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  simp only [p, mul_one]
  linarith

end BallBound

/-! ## Five vertices: the case `n = 2` -/

section Two

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℕ}

omit [DecidableEq ι] in
/-- A partial row sum bounds the row of `A u` from below. -/
lemma sum_le_mulVec {u : ι → ℝ} (hu : ∀ t, 0 ≤ u t) (e : ι) (T : Finset ι) :
    ∑ t ∈ T, (A e t : ℝ) * u t ≤ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ u) e := by
  simp only [mulVec, dotProduct, map_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun t _ _ => mul_nonneg (Nat.cast_nonneg _) (hu t)

/-- **First test vector for `n = 2`**: `1` on `s`, `μ` on `x`, `μ⁻¹` on `f`, `1` on `p`. -/
lemma le_perronRoot_V2 [Nonempty ι] (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    {s x f p : ι} (hsx : s ≠ x) (hsf : s ≠ f) (hsp : s ≠ p) (hxf : x ≠ f) (hxp : x ≠ p)
    (hfp : f ≠ p) (h1 : 0 < A s x) (h2 : 2 ≤ A x s) (h3 : 0 < A x f)
    (hf : 2 ≤ A f s ∨ 0 < A f x ∨ 0 < A f p) (hp : 2 ≤ A p s ∨ 0 < A p x) {μ : ℝ}
    (hμ : 1 < μ) (hμ3 : μ ^ 3 ≤ 2 * μ + 1) : μ ≤ perronRoot A hA := by
  have hμ0 : 0 < μ := by linarith
  have hμ2 : μ ≤ 2 := by
    by_contra h
    push Not at h
    have : μ ^ 3 = μ * μ * μ := by ring
    nlinarith [mul_pos hμ0 hμ0]
  set u : ι → ℝ := fun i => if i = s then 1 else if i = x then μ else if i = f then μ⁻¹ else
    if i = p then 1 else 0 with hu
  have hus : u s = 1 := by simp [u]
  have hux : u x = μ := by simp [u, hsx.symm]
  have huf : u f = μ⁻¹ := by simp [u, hsf.symm, hxf.symm]
  have hup : u p = 1 := by simp [u, hsp.symm, hxp.symm, hfp.symm]
  have hu0 : ∀ t, 0 ≤ u t := fun t => by
    have : 0 < μ⁻¹ := inv_pos.mpr hμ0
    simp only [u]; split_ifs <;> linarith
  have hc : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  refine le_perronRoot_of_le_mulVec A hA u μ hu0 s (by rw [hus]; norm_num) fun i => ?_
  by_cases his : i = s
  · subst his
    have := sum_le_mulVec (A := A) hu0 i {x}
    rw [Finset.sum_singleton, hux] at this
    have : (1 : ℝ) ≤ A i x := hc h1
    rw [hus]; nlinarith
  by_cases hix : i = x
  · subst hix
    have := sum_le_mulVec (A := A) hu0 i {s, f}
    rw [Finset.sum_pair hsf, hus, huf] at this
    have h2' : (2 : ℝ) ≤ A i s := hc h2
    have h3' : (1 : ℝ) ≤ A i f := hc h3
    have hinv : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0.ne'
    have : 0 < μ⁻¹ := by positivity
    rw [hux]
    have hk : μ * μ ≤ 2 + μ⁻¹ := by
      have : μ ^ 3 * μ⁻¹ ≤ (2 * μ + 1) * μ⁻¹ := mul_le_mul_of_nonneg_right hμ3 this.le
      have e1 : μ ^ 3 * μ⁻¹ = μ * μ := by field_simp
      have e2 : (2 * μ + 1) * μ⁻¹ = 2 + μ⁻¹ := by field_simp
      linarith
    nlinarith
  by_cases hif : i = f
  · subst hif
    have := sum_le_mulVec (A := A) hu0 i {s, x, p}
    rw [Finset.sum_insert (by simp [hsx, hsp]), Finset.sum_pair hxp, hus, hux, hup] at this
    rw [huf, mul_inv_cancel₀ hμ0.ne']
    have h0 : ∀ t, (0 : ℝ) ≤ A i t := fun t => Nat.cast_nonneg _
    rcases hf with h | h | h
    · have : (2 : ℝ) ≤ A i s := hc h
      nlinarith [h0 x, h0 p]
    · have : (1 : ℝ) ≤ A i x := hc h
      nlinarith [h0 s, h0 p]
    · have : (1 : ℝ) ≤ A i p := hc h
      nlinarith [h0 s, h0 x]
  by_cases hip : i = p
  · subst hip
    have := sum_le_mulVec (A := A) hu0 i {s, x}
    rw [Finset.sum_pair hsx, hus, hux] at this
    rw [hup]
    have h0 : ∀ t, (0 : ℝ) ≤ A i t := fun t => Nat.cast_nonneg _
    rcases hp with h | h
    · have : (2 : ℝ) ≤ A i s := hc h
      nlinarith [h0 x]
    · have : (1 : ℝ) ≤ A i x := hc h
      nlinarith [h0 s]
  · have : u i = 0 := by simp [u, his, hix, hif, hip]
    rw [this, mul_zero]
    simpa using sum_le_mulVec (A := A) hu0 i ∅

/-- **Second test vector for `n = 2`**: `1` on `s`, `μ` on `y₁`, `(2μ + 3)/μ²` on `x₁`, `3/μ` on
`x₂`, `1` on `y₂`. -/
lemma le_perronRoot_V4 [Nonempty ι] (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    {s y₁ x₁ x₂ y₂ : ι} (hsy₁ : s ≠ y₁) (hsx₁ : s ≠ x₁) (hsx₂ : s ≠ x₂) (hsy₂ : s ≠ y₂)
    (hy₁x₁ : y₁ ≠ x₁) (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂)
    (hx₂y₂ : x₂ ≠ y₂)
    (h1 : 0 < A s y₁) (h2 : 0 < A y₁ x₁) (h3 : 2 ≤ A x₁ s) (h4 : 0 < A x₁ x₂) (h5 : 2 ≤ A x₂ s)
    (h6 : 0 < A x₂ x₂ ∨ 0 < A x₂ y₂) (h7 : 2 ≤ A y₂ s ∨ 0 < A y₂ y₁ ∨ 0 < A y₂ x₁) {μ : ℝ}
    (hμ : 1 < μ) (hμ4 : μ ^ 4 ≤ 2 * μ + 3) : μ ≤ perronRoot A hA := by
  have hμ0 : 0 < μ := by linarith
  have hμ2 : μ ≤ 2 := by
    by_contra h
    push Not at h
    have : μ ^ 4 = μ * (μ * (μ * μ)) := by ring
    have h4 : 4 < μ * μ := by nlinarith
    have h8 : 8 < μ * (μ * μ) := by nlinarith
    have h8' : 8 * μ < μ * (μ * (μ * μ)) := by nlinarith
    nlinarith
  set a : ℝ := (2 * μ + 3) / μ ^ 2
  set u : ι → ℝ := fun i => if i = s then 1 else if i = y₁ then μ else if i = x₁ then a else
    if i = x₂ then 3 / μ else if i = y₂ then 1 else 0 with hu
  have hus : u s = 1 := by simp [u]
  have huy₁ : u y₁ = μ := by simp [u, Ne.symm hsy₁]
  have hux₁ : u x₁ = a := by simp [u, Ne.symm hsx₁, Ne.symm hy₁x₁]
  have hux₂ : u x₂ = 3 / μ := by simp [u, Ne.symm hsx₂, Ne.symm hy₁x₂, Ne.symm hx₁x₂]
  have huy₂ : u y₂ = 1 := by
    simp [u, Ne.symm hsy₂, Ne.symm hy₁y₂, Ne.symm hx₁y₂, Ne.symm hx₂y₂]
  have ha0 : 0 < a := by positivity
  have h3μ0 : 0 < 3 / μ := by positivity
  have hu0 : ∀ t, 0 ≤ u t := fun t => by
    simp only [u]; split_ifs <;> linarith
  have hc : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have h0 : ∀ i t, (0 : ℝ) ≤ A i t := fun i t => Nat.cast_nonneg _
  have hμa : μ * a = 2 + 3 / μ := by simp only [a]; field_simp
  have haμ : μ ≤ a := by
    simp only [a]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have hμμ : μ * μ ≤ a := by
    simp only [a]; rw [le_div_iff₀ (by positivity)]; nlinarith
  have h3μ : 1 ≤ 3 / μ := by rw [le_div_iff₀ hμ0]; linarith
  refine le_perronRoot_of_le_mulVec A hA u μ hu0 s (by rw [hus]; norm_num) fun i => ?_
  by_cases his : i = s
  · subst his
    have := sum_le_mulVec (A := A) hu0 i {y₁}
    rw [Finset.sum_singleton, huy₁] at this
    have : (1 : ℝ) ≤ A i y₁ := hc h1
    rw [hus]; nlinarith
  by_cases hiy₁ : i = y₁
  · subst hiy₁
    have := sum_le_mulVec (A := A) hu0 i {x₁}
    rw [Finset.sum_singleton, hux₁] at this
    have : (1 : ℝ) ≤ A i x₁ := hc h2
    rw [huy₁]; nlinarith
  by_cases hix₁ : i = x₁
  · subst hix₁
    have := sum_le_mulVec (A := A) hu0 i {s, x₂}
    rw [Finset.sum_pair hsx₂, hus, hux₂] at this
    have h3' : (2 : ℝ) ≤ A i s := hc h3
    have h4' : (1 : ℝ) ≤ A i x₂ := hc h4
    rw [hux₁, hμa]
    have : 0 ≤ 3 / μ := by positivity
    nlinarith
  by_cases hix₂ : i = x₂
  · subst hix₂
    have := sum_le_mulVec (A := A) hu0 i {s, i, y₂}
    rw [Finset.sum_insert (by simp [hsx₂, hsy₂]), Finset.sum_pair hx₂y₂, hus, hux₂, huy₂]
      at this
    have h5' : (2 : ℝ) ≤ A i s := hc h5
    rw [hux₂, mul_div_cancel₀ _ hμ0.ne']
    rcases h6 with h | h
    · have : (1 : ℝ) ≤ A i i := hc h
      nlinarith [h0 i y₂]
    · have : (1 : ℝ) ≤ A i y₂ := hc h
      nlinarith [h0 i i]
  by_cases hiy₂ : i = y₂
  · subst hiy₂
    have := sum_le_mulVec (A := A) hu0 i {s, y₁, x₁}
    rw [Finset.sum_insert (by simp [hsy₁, hsx₁]), Finset.sum_pair hy₁x₁, hus, huy₁, hux₁]
      at this
    rw [huy₂]
    rcases h7 with h | h | h
    · have : (2 : ℝ) ≤ A i s := hc h
      nlinarith [h0 i y₁, h0 i x₁]
    · have : (1 : ℝ) ≤ A i y₁ := hc h
      nlinarith [h0 i s, h0 i x₁]
    · have : (1 : ℝ) ≤ A i x₁ := hc h
      nlinarith [h0 i s, h0 i y₁]
  · have : u i = 0 := by simp [u, his, hiy₁, hix₁, hix₂, hiy₂]
    rw [this, mul_zero]
    simpa using sum_le_mulVec (A := A) hu0 i ∅

omit [Fintype ι] [DecidableEq ι] in
/-- An irreducible matrix has a positive entry in every row. -/
lemma exists_pos_row (hT : ∀ a b, Relation.TransGen (fun a b => 0 < A a b) a b) (e : ι) :
    ∃ t, 0 < A e t := by
  obtain ⟨t, ht, -⟩ := Relation.TransGen.head'_iff.mp (hT e e)
  exact ⟨t, ht⟩

omit [Fintype ι] in
/-- A vertex `a` that reaches `b ≠ a` has an arc to a vertex other than `a`. -/
lemma exists_arc_ne (hT : ∀ a b, Relation.TransGen (fun a b => 0 < A a b) a b) {a b : ι}
    (hab : a ≠ b) : ∃ u, u ≠ a ∧ 0 < A a u := by
  obtain ⟨r, hr, u, hu, hru⟩ := Walks.exists_exit (R := {a}) (hT a b) (by simp) (by simpa using hab.symm)
  rw [Finset.mem_singleton] at hr hu
  subst hr
  exact ⟨u, hu, hru⟩

/-- **The case `n = 2`.** Five vertices: the root `s`, two near vertices `Nn` and two far ones.
Rows with `A e s = 0` point into `Nn`; rows with `A e s > 0` have `A e s ≥ 2` and an arc to a far
vertex; at least two rows have `A e s > 0`; `A s s = 0`. Then `μ ≤ perronRoot A` as soon as
`μ³ ≤ 2μ + 1` and `μ⁴ ≤ 2μ + 3`. -/
theorem le_perronRoot_two [Nonempty ι] (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) {s : ι}
    {Nn : Finset ι} (hcard : Fintype.card ι = 5) (hN : Nn.card = 2) (hsN : s ∉ Nn)
    (hss : A s s = 0) (hY : ∀ e t, A e s = 0 → 0 < A e t → t ∈ Nn)
    (h2 : ∀ e, 0 < A e s → 2 ≤ A e s) (hF : ∀ e, 0 < A e s → ∃ t, t ≠ s ∧ t ∉ Nn ∧ 0 < A e t)
    (hX : 2 ≤ (Finset.univ.filter fun e => 0 < A e s).card) {μ : ℝ} (hμ : 1 < μ)
    (hμ3 : μ ^ 3 ≤ 2 * μ + 1) (hμ4 : μ ^ 4 ≤ 2 * μ + 3) : μ ≤ perronRoot A hA := by
  have hT := (isIrreducible_nat_iff_transGen A).mp hA
  -- the other near vertex
  have hother : ∀ a ∈ Nn, ∃ b ∈ Nn, b ≠ a ∧ ∀ c ∈ Nn, c = a ∨ c = b := by
    intro a ha
    obtain ⟨a', b', hab, rfl⟩ := Finset.card_eq_two.mp hN
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl
    · exact ⟨b', Or.inr rfl, hab.symm, fun c hc => hc⟩
    · exact ⟨a', Or.inl rfl, hab, fun c hc => hc.symm⟩
  obtain ⟨t, hst⟩ := exists_pos_row hT s
  have htN : t ∈ Nn := hY s t hss hst
  have hts : t ≠ s := fun h => hsN (h ▸ htN)
  by_cases htX : 0 < A t s
  · -- (A) the root has an arc to a row with stem letters
    obtain ⟨p, hpN, hpt, hNtp⟩ := hother t htN
    obtain ⟨f, hfs, hfN, htf⟩ := hF t htX
    have hps : p ≠ s := fun h => hsN (h ▸ hpN)
    have hft : f ≠ t := fun h => hfN (h ▸ htN)
    have hfp : f ≠ p := fun h => hfN (h ▸ hpN)
    refine le_perronRoot_V2 hA hts.symm hfs.symm hps.symm hft.symm hpt.symm hfp hst
      (h2 t htX) htf ?_ ?_ hμ hμ3
    · by_cases hf : 0 < A f s
      · exact Or.inl (h2 f hf)
      · obtain ⟨u, hu⟩ := exists_pos_row hT f
        rcases hNtp u (hY f u (Nat.eq_zero_of_not_pos hf) hu) with rfl | rfl
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr hu)
    · by_cases hp : 0 < A p s
      · exact Or.inl (h2 p hp)
      · obtain ⟨u, hup, hu⟩ := exists_arc_ne hT hps
        rcases hNtp u (hY p u (Nat.eq_zero_of_not_pos hp) hu) with rfl | rfl
        · exact Or.inr hu
        · exact absurd rfl hup
  · -- (B) the root only has arcs to rows without stem letters
    have hts0 : A t s = 0 := Nat.eq_zero_of_not_pos htX
    obtain ⟨x₁, hx₁N, hx₁t, hNtx⟩ := hother t htN
    have hx₁s : x₁ ≠ s := fun h => hsN (h ▸ hx₁N)
    -- `t → x₁`
    have htx₁ : 0 < A t x₁ := by
      obtain ⟨u, hut, hu⟩ := exists_arc_ne hT hts
      rcases hNtx u (hY t u hts0 hu) with rfl | rfl
      · exact absurd rfl hut
      · exact hu
    -- `x₁` has stem letters
    have hx₁X : 0 < A x₁ s := by
      obtain ⟨r, hr, u, hu, hru⟩ := Walks.exists_exit (R := Nn) (hT t s) htN hsN
      by_cases hrs : 0 < A r s
      · rcases hNtx r hr with rfl | rfl
        · exact absurd hrs htX
        · exact hrs
      · exact absurd (hY r u (Nat.eq_zero_of_not_pos hrs) hru) hu
    obtain ⟨r₀, hr₀s, hr₀N, hx₁r₀⟩ := hF x₁ hx₁X
    have hr₀t : r₀ ≠ t := fun h => hr₀N (h ▸ htN)
    have hr₀x₁ : r₀ ≠ x₁ := fun h => hr₀N (h ▸ hx₁N)
    -- the fifth vertex
    obtain ⟨r', hr'⟩ : ∃ r', r' ∉ ({s, t, x₁, r₀} : Finset ι) := by
      by_contra h
      push Not at h
      have h4 : ({s, t, x₁, r₀} : Finset ι).card ≤ 4 := Finset.card_le_four
      have : (Finset.univ : Finset ι) ⊆ {s, t, x₁, r₀} := fun x _ => h x
      have := Finset.card_le_card this
      rw [Finset.card_univ, hcard] at this
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    obtain ⟨hr's, hr't, hr'x₁, hr'r₀⟩ : r' ≠ s ∧ r' ≠ t ∧ r' ≠ x₁ ∧ r' ≠ r₀ := hr'
    have hr'N : r' ∉ Nn := by
      intro h
      rcases hNtx r' h with h | h
      · exact hr't h
      · exact hr'x₁ h
    have hall : ∀ v, v = s ∨ v = t ∨ v = x₁ ∨ v = r₀ ∨ v = r' := by
      have hsub : ({s, t, x₁, r₀, r'} : Finset ι) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hr'r₀.symm]
        · simp [hr₀x₁.symm, hr'x₁.symm]
        · simp [hx₁t.symm, hr₀t.symm, hr't.symm]
        · simp [hts.symm, hx₁s.symm, hr₀s.symm, hr's.symm]
      intro v
      have := hsub ▸ Finset.mem_univ v
      simpa using this
    -- far vertices are `r₀` and `r'`
    have hfar : ∀ v, v ≠ s → v ∉ Nn → v = r₀ ∨ v = r' := by
      intro v hvs hvN
      rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hvs
      · exact absurd htN hvN
      · exact absurd hx₁N hvN
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hnear : ∀ e, A e s = 0 → ∀ u, 0 < A e u → u = t ∨ u = x₁ := fun e he u hu =>
      hNtx u (hY e u he hu)
    by_cases hr₀X : 0 < A r₀ s
    · refine le_perronRoot_V4 hA hts.symm hx₁s.symm hr₀s.symm hr's.symm hx₁t.symm hr₀t.symm
        hr't.symm hr₀x₁.symm hr'x₁.symm hr'r₀.symm hst htx₁ (h2 x₁ hx₁X) hx₁r₀ (h2 r₀ hr₀X) ?_ ?_
        hμ hμ4
      · obtain ⟨v, hvs, hvN, hv⟩ := hF r₀ hr₀X
        rcases hfar v hvs hvN with rfl | rfl
        · exact Or.inl hv
        · exact Or.inr hv
      · by_cases h : 0 < A r' s
        · exact Or.inl (h2 r' h)
        · obtain ⟨u, hu⟩ := exists_pos_row hT r'
          rcases hnear r' (Nat.eq_zero_of_not_pos h) u hu with rfl | rfl
          · exact Or.inr (Or.inl hu)
          · exact Or.inr (Or.inr hu)
    · -- then `r'` has stem letters and `x₁ → r'`
      have hr'X : 0 < A r' s := by
        by_contra h
        have hsub : (Finset.univ.filter fun e => 0 < A e s) ⊆ {x₁} := by
          intro e he
          rw [Finset.mem_filter] at he
          rw [Finset.mem_singleton]
          rcases hall e with rfl | rfl | rfl | rfl | rfl
          · rw [hss] at he; exact absurd he.2 (lt_irrefl 0)
          · exact absurd he.2 htX
          · rfl
          · exact absurd he.2 hr₀X
          · exact absurd he.2 h
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        omega
      have hx₁r' : 0 < A x₁ r' := by
        obtain ⟨r, hr, u, hu, hru⟩ := Walks.exists_exit (R := Finset.univ.erase r')
          (hT x₁ r') (by simp [hr'x₁.symm]) (by simp)
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hr hu
        subst hu
        by_cases hrs : 0 < A r s
        · rcases hall r with rfl | rfl | rfl | rfl | rfl
          · rw [hss] at hrs; exact absurd hrs (lt_irrefl 0)
          · exact absurd hrs htX
          · exact hru
          · exact absurd hrs hr₀X
          · exact absurd rfl hr
        · exact absurd (hY r _ (Nat.eq_zero_of_not_pos hrs) hru) hr'N
      refine le_perronRoot_V4 hA hts.symm hx₁s.symm hr's.symm hr₀s.symm hx₁t.symm hr't.symm
        hr₀t.symm hr'x₁.symm hr₀x₁.symm hr'r₀ hst htx₁ (h2 x₁ hx₁X) hx₁r' (h2 r' hr'X) ?_ ?_
        hμ hμ4
      · obtain ⟨v, hvs, hvN, hv⟩ := hF r' hr'X
        rcases hfar v hvs hvN with rfl | rfl
        · exact Or.inr hv
        · exact Or.inl hv
      · obtain ⟨u, hu⟩ := exists_pos_row hT r₀
        rcases hnear r₀ (Nat.eq_zero_of_not_pos hr₀X) u hu with rfl | rfl
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr hu)

end Two

/-! ## The root inequalities -/

section Real

/-- For `n ≥ 3`, `stretch1 n ≤ 1.45`. -/
lemma stretch1_le_145 {n : ℕ} (hn : 3 ≤ n) : stretch1 n ≤ 29 / 20 := by
  obtain ⟨hμ, hμm⟩ := stretch1_spec (by omega : 2 ≤ n)
  set μ := stretch1 n
  by_contra h
  push Not at h
  have h6 : μ ^ 6 ≤ μ ^ (2 * n) := pow_le_pow_right₀ hμ.le (by omega)
  have h2 : (29 / 20 : ℝ) ^ 2 < μ ^ 2 := by nlinarith
  have h4 : μ ^ 4 = μ ^ 2 * μ ^ 2 := by ring
  have h4' : (4 : ℝ) < μ ^ 4 := by nlinarith
  have h5 : (9 / 5 : ℝ) < μ ^ 4 * (μ - 1) := by nlinarith
  have h66 : μ ^ 6 * (μ - 1) = μ ^ 2 * (μ ^ 4 * (μ - 1)) := by ring
  have : μ ^ 6 * (μ - 1) ≤ μ ^ 2 + 1 := by
    rw [← hμm]; exact mul_le_mul_of_nonneg_right h6 (by linarith)
  nlinarith

/-- For `n ≥ 3`, `2 μⁿ ≥ μ² + 3` where `μ = stretch1 n`. -/
lemma two_pow_ge {n : ℕ} (hn : 3 ≤ n) : stretch1 n ^ 2 + 3 ≤ 2 * stretch1 n ^ n := by
  obtain ⟨hμ, hμm⟩ := stretch1_spec (by omega : 2 ≤ n)
  have hle := stretch1_le_145 hn
  set μ := stretch1 n
  set P := μ ^ n
  have hP0 : 0 < P := by positivity
  have hPP : P ^ 2 * (μ - 1) = μ ^ 2 + 1 := by
    rw [← hμm, ← pow_mul, mul_comm n 2]
  have hq : (μ - 1) * (μ ^ 2 + 3) ^ 2 ≤ 4 * (μ ^ 2 + 1) := by
    have h1 : 0 ≤ μ - 1 := by linarith
    have h2 : 0 ≤ 29 / 20 - μ := by linarith
    nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h1,
      mul_nonneg (mul_nonneg h1 h1) h1, mul_nonneg (mul_nonneg h1 h1) h2,
      mul_nonneg (mul_nonneg (mul_nonneg h1 h1) h1) h1]
  have h3 : (μ ^ 2 + 3) ^ 2 ≤ (2 * P) ^ 2 := by
    have h1 : 0 < μ - 1 := by linarith
    have : (μ - 1) * (μ ^ 2 + 3) ^ 2 ≤ (μ - 1) * (2 * P) ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this h1
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3

/-- The root inequality for the ball bound: `μ ≤ 2 ∑_{j<n} μ^-(n+j)` for `n ≥ 3`. -/
lemma stretch1_le_sum {n : ℕ} (hn : 3 ≤ n) :
    stretch1 n ≤ 2 * ∑ j ∈ Finset.range n, (stretch1 n)⁻¹ ^ (n + j) := by
  obtain ⟨hμ, hμm⟩ := stretch1_spec (by omega : 2 ≤ n)
  have hP := two_pow_ge hn
  set μ := stretch1 n
  have hμ0 : 0 < μ := by linarith
  set T := ∑ j ∈ Finset.range n, μ⁻¹ ^ (n + j)
  -- `T μ^(2n) = μ (1 + μ + ⋯ + μ^(n-1))`
  have h1 : T * μ ^ (2 * n) = ∑ j ∈ Finset.range n, μ ^ (j + 1) := by
    rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun j => μ ^ (j + 1)) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have : μ ^ (2 * n) = μ ^ (n + j) * μ ^ (n - 1 - j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0.ne', one_pow, one_mul]
  have h2 : (∑ j ∈ Finset.range n, μ ^ (j + 1)) * (μ - 1) = μ * (μ ^ n - 1) := by
    have := geom_sum_mul μ n
    rw [← this, ← mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : T * (μ ^ 2 + 1) = μ * (μ ^ n - 1) := by
    rw [← hμm, ← mul_assoc, h1, h2]
  nlinarith

/-- `stretch1 2 ≤ 1.572`. -/
lemma stretch1_two_le : stretch1 2 ≤ 393 / 250 := by
  obtain ⟨hμ, hμm⟩ := stretch1_spec (le_refl 2)
  set μ := stretch1 2
  by_contra h
  push Not at h
  have h4 : μ ^ (2 * 2) * (μ - 1) = μ ^ 2 * (μ ^ 2 * (μ - 1)) := by ring
  have hsq : (393 / 250 : ℝ) ^ 2 < μ ^ 2 := by nlinarith
  have h1 : (7 / 5 : ℝ) < μ ^ 2 * (μ - 1) := by nlinarith
  nlinarith

/-- The root inequalities used for `n = 2`. -/
lemma stretch1_two_ineqs : stretch1 2 ^ 3 ≤ 2 * stretch1 2 + 1 ∧
    stretch1 2 ^ 4 ≤ 2 * stretch1 2 + 3 := by
  have hle := stretch1_two_le
  obtain ⟨hμ, -⟩ := stretch1_spec (le_refl 2)
  set μ := stretch1 2
  have h1 : 0 ≤ μ - 1 := by linarith
  have h2 : 0 ≤ 393 / 250 - μ := by linarith
  constructor
  · nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h1, mul_nonneg (mul_nonneg h1 h1) h1]
  · nlinarith [mul_nonneg h1 h2, mul_nonneg (mul_nonneg h1 h2) h1, mul_nonneg (mul_nonneg h1 h1) h1,
      mul_nonneg (mul_nonneg (mul_nonneg h1 h1) h1) h1, mul_nonneg (mul_nonneg (mul_nonneg h1 h1) h1) h2]

end Real

end Barbell.B1Collapse

namespace Barbell

/-- **`barbell1`, lower bound, collapse case.** If the vertex map sends both vertices to the same
vertex, the stretch factor is at least `stretch1 n`. -/
theorem barbell1_lower_collapse {n : ℕ} (hn : 2 ≤ n) (f : GraphMap (barbellGraph n 1))
    (hf : f.IsIrreducibleTrainTrack) (hφ : f.vmap false = f.vmap true) :
    stretch1 n ≤ f.stretchFactor hf := by
  classical
  have hc := B1Collapse.closed_of_collapse f hφ
  set c := f.vmap false
  have hirr := hf.irreducible
  unfold GraphMap.stretchFactor
  have hμ2 : stretch1 n ≤ 2 := by
    rcases eq_or_lt_of_le hn with rfl | h3
    · linarith [B1Collapse.stretch1_two_le]
    · linarith [B1Collapse.stretch1_le_145 h3]
  by_cases hSS : 0 < f.transitionMatrix (S 0) (S 0)
  · exact hμ2.trans (two_le_perronRoot_of_diag f.transitionMatrix hirr (S 0)
      (B1Collapse.two_le_of_pos hc hSS))
  have hss : f.transitionMatrix (S 0) (S 0) = 0 := Nat.eq_zero_of_not_pos hSS
  have hY : ∀ e t, f.transitionMatrix e (S 0) = 0 → 0 < f.transitionMatrix e t →
      t ∈ B1Collapse.nearSet n c := fun e t he ht => B1Collapse.mem_nearSet hc he ht
  have h2 : ∀ e, 0 < f.transitionMatrix e (S 0) → 2 ≤ f.transitionMatrix e (S 0) :=
    fun e he => B1Collapse.two_le_of_pos hc he
  have hX := B1Collapse.card_stemRows hf.homotopyEquiv hc
  rcases eq_or_lt_of_le hn with rfl | h3
  · obtain ⟨h3, h4⟩ := B1Collapse.stretch1_two_ineqs
    exact B1Collapse.le_perronRoot_two hirr (s := S 0) (Nn := B1Collapse.nearSet 2 c)
      (by rw [B1Collapse.card_E]) (B1Collapse.card_nearSet c) (B1Collapse.S_not_mem_nearSet c)
      hss hY h2 (fun e he => B1Collapse.exists_far hc he) hX (stretch1_spec le_rfl).1 h3 h4
  · exact B1Collapse.le_perronRoot_of_ball hirr (s := S 0) (Nn := B1Collapse.nearSet n c)
      (by omega) B1Collapse.card_E (B1Collapse.card_nearSet c).le hss hY h2 hX
      (stretch1_spec hn).1.le (B1Collapse.stretch1_le_sum h3)

end Barbell
