import «Proven Examples».Barbell
import PerronFrobenius.TwoRoots
import Mathlib.Analysis.Complex.ExponentialBounds

open Matrix TrainTrack

/-!
# The minimal stretch factor of `barbell2` (Lean 4)

`barbell2 n = barbellGraph n 2` is the website's `n(0-0) 0-1 0-1 n(1-1)`: `n` loops `Aᵢ` at `0`,
`n` loops `Bᵢ` at `1`, and two stems `S₀, S₁` from `0` to `1`. Its rank is `2n + 1`.

`Barbell.barbell2_upper` (`Barbell.lean`) gives an irreducible train track map with stretch factor
`stretch2 n`, the root `> 1` of `x^(2n) (x - 1) = 1`. This file proves that no irreducible train
track map does better.

## Main statements

* `Barbell.barbell2_lower` : every irreducible train track map of `barbell2 n` has stretch factor
  at least `stretch2 n`.
* `Barbell.barbell2_min_stretchFactor` : **the problem statement** — the minimum is attained.

## Proof

The vertex map either permutes the two vertices or collapses them.

* **Permuting.** Each stem goes to a path between different vertices, so its image has an odd number
  of stem letters; each loop goes to a closed path, so its image has an even number. A reduced closed
  path whose only letters are two copies of one stem does not exist. These are the hypotheses of the
  two-root bound `Walks.le_perronRoot_two_roots` with the stems as roots.
* **Collapsing** to a vertex `c`. Every image is a closed path at `c`, so far loops (the loops not
  at `c`) occur only in images with at least two stem letters. Since `f` is a homotopy equivalence,
  the images of at least `n + 1` edges contain stem letters (a rank count on `H₁`). This gives entry
  sum at least `4n + 3`, and Ham–Song gives `λ^(2n+2) ≥ 2n + 2 ≥ stretch2 n ^ (2n+2)` for `n ≥ 2`.
  For `n = 1` Ham–Song settles the case of three or more such edges; with exactly two (the near loop
  `L` and one more edge `x`), an explicit test vector (`1` on `L`, `μ⁻¹` on the edges going to `L`,
  `μ⁻² Q` on `x`) gives `λ ≥ stretch2 1` (`lower_one_collapse`).
-/

namespace Barbell

variable {n m : ℕ}

/-! ## Paths in a barbell -/

section Paths

lemma start_inl (l : Fin n ⊕ Fin n) (b : Bool) :
    (barbellGraph n m).start (Sum.inl l, b) = l.isRight := by
  cases b <;> rfl
lemma finish_inl (l : Fin n ⊕ Fin n) (b : Bool) :
    (barbellGraph n m).finish (Sum.inl l, b) = l.isRight := by
  cases b <;> rfl
lemma start_inr (j : Fin m) (b : Bool) : (barbellGraph n m).start (Sum.inr j, b) = !b := by
  cases b <;> rfl
lemma finish_inr (j : Fin m) (b : Bool) : (barbellGraph n m).finish (Sum.inr j, b) = b := by
  cases b <;> rfl

/-- Stem letters of a path. -/
def stems (l : List (barbellGraph n m).Letter) : ℕ := l.countP fun a => a.1.isRight

/-- A path crosses the stems an odd number of times iff its ends differ. -/
lemma stems_parity : ∀ {u w : Bool} {l : List (barbellGraph n m).Letter},
    (barbellGraph n m).IsPath u w l → stems l % 2 = if u = w then 0 else 1
  | u, w, [], hp => by simp at hp; simp [hp, stems]
  | u, w, a :: l, hp => by
    obtain ⟨hs, hp'⟩ := hp
    have ih := stems_parity hp'
    unfold stems at ih ⊢
    rcases a with ⟨x | j, b⟩
    · rw [start_inl] at hs; rw [finish_inl] at ih
      subst hs
      simpa [List.countP_cons] using ih
    · rw [start_inr] at hs; rw [finish_inr] at ih
      subst hs
      simp only [List.countP_cons, Sum.isRight_inr, if_true]
      cases b <;> cases w <;> simp at ih ⊢ <;> omega

/-- A path that visits a letter starting away from its first vertex crosses a stem. -/
lemma stems_pos_of_mem : ∀ {u w : Bool} {l : List (barbellGraph n m).Letter},
    (barbellGraph n m).IsPath u w l → ∀ a ∈ l, (barbellGraph n m).start a ≠ u → 0 < stems l
  | u, w, [], _, a, ha, _ => by simp at ha
  | u, w, b :: l, hp, a, ha, hau => by
    obtain ⟨hs, hp'⟩ := hp
    unfold stems
    rcases b with ⟨x | j, c⟩
    · rw [List.countP_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd hs hau
      · have : (barbellGraph n m).finish (Sum.inl x, c) = u := by
          rw [finish_inl, ← hs, start_inl]
        rw [this] at hp'
        have := stems_pos_of_mem hp' a ha hau
        unfold stems at this
        omega
    · simp [List.countP_cons]

end Paths

/-! ## Two stems -/

section Two

lemma stems_eq (l : List (barbellGraph n 2).Letter) :
    stems l = l.countP (fun a => a.1 = S 0) + l.countP (fun a => a.1 = S 1) := by
  induction l with
  | nil => simp [stems]
  | cons a l ih =>
    unfold stems at ih ⊢
    simp only [List.countP_cons, ih]
    rcases a with ⟨x | j, b⟩
    · simp
    · fin_cases j <;> simp <;> omega

lemma card_E : Fintype.card (barbellGraph n 2).E = 2 * n + 2 := by
  simp only [Fintype.card_sum, Fintype.card_fin]; ring

/-- No reduced path consists of exactly two letters on one stem. -/
lemma not_two_stem {u w : Bool} {l : List (barbellGraph n 2).Letter}
    (hp : (barbellGraph n 2).IsPath u w l) (hr : FreeGroup.IsReduced l) (hlen : l.length = 2)
    (j : Fin 2) (hall : ∀ a ∈ l, a.1 = S j) : False := by
  match l, hlen with
  | [a, b], _ =>
    have ha := hall a (by simp)
    have hb := hall b (by simp)
    obtain ⟨a, β⟩ := a
    obtain ⟨b, γ⟩ := b
    simp only at ha hb
    subst ha hb
    have hβγ : β = γ := FreeGroup.isReduced_cons_cons.mp hr |>.1 rfl
    obtain ⟨-, hs, -⟩ := hp
    rw [finish_inr, start_inr, hβγ] at hs
    cases γ <;> simp at hs

variable (f : GraphMap (barbellGraph n 2))

lemma rowSum_eq (e : (barbellGraph n 2).E) :
    ∑ t, f.transitionMatrix e t = (f.emap e).length :=
  GraphMap.outDeg_transitionMatrix f e

lemma stems_emap (e : (barbellGraph n 2).E) :
    stems (f.emap e) = f.transitionMatrix e (S 0) + f.transitionMatrix e (S 1) :=
  stems_eq _

/-- **Permuting case.** If the vertex map is a bijection, the stretch factor is at least
`stretch2 n`. -/
theorem lower_of_perm (hn : 1 ≤ n) (hf : f.IsIrreducibleTrainTrack)
    (hφ : f.vmap false ≠ f.vmap true) : stretch2 n ≤ f.stretchFactor hf := by
  have hS : (S 0 : (barbellGraph n 2).E) ≠ S 1 := by simp
  refine Walks.le_perronRoot_two_roots hf.irreducible hS ⟨A ⟨0, hn⟩, by simp, by simp⟩
    ?_ ?_ ?_ ?_ stretch2_spec.1 ?_
  · rw [← stems_emap, Nat.odd_iff, stems_parity (f.isPath _)]
    simp [hφ]
  · rw [← stems_emap, Nat.odd_iff, stems_parity (f.isPath _)]
    simp [hφ]
  · intro x hx0 hx1
    rcases x with l | j
    · rw [← stems_emap, Nat.even_iff, stems_parity (f.isPath _)]
      simp
    · fin_cases j
      · exact absurd rfl hx0
      · exact absurd rfl hx1
  · intro x hx0 hx1 h2
    by_contra hz
    simp only [not_exists, not_and, not_lt, Nat.le_zero] at hz
    have hlen : (f.emap x).length = 2 := by
      rw [← rowSum_eq, ← Finset.sum_subset (Finset.subset_univ {S 0, S 1})
        (fun z _ hz' => hz z (by simp at hz'; exact hz'.1) (by simp at hz'; exact hz'.2)),
        Finset.sum_pair hS]
      omega
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, f.transitionMatrix x (S j) = 2 := by
      rcases h2 with h | h
      · exact ⟨0, h.1⟩
      · exact ⟨1, h.2⟩
    have hall : ∀ a ∈ f.emap x, a.1 = S j := by
      have : (f.emap x).countP (fun a => a.1 = S j) = (f.emap x).length := by
        rw [hlen]; exact hj
      have := List.countP_eq_length.mp this
      simpa using this
    exact not_two_stem (f.isPath x) (f.isReduced x) hlen j hall
  · rw [card_E, Nat.add_sub_cancel]
    exact stretch2_spec.2

/-! ### Collapsing -/

/-- The loops away from the vertex `c`. -/
def isFar (c : Bool) : (barbellGraph n 2).E → Bool
  | Sum.inl l => l.isRight != c
  | Sum.inr _ => false

/-- The far loops. -/
def far (n : ℕ) (c : Bool) : Finset (barbellGraph n 2).E := Finset.univ.filter fun e => isFar c e

@[simp] lemma isFar_inl (c : Bool) (l : Fin n ⊕ Fin n) :
    isFar c (Sum.inl l : (barbellGraph n 2).E) = (l.isRight != c) := rfl
@[simp] lemma isFar_inr (c : Bool) (j : Fin 2) :
    isFar (n := n) c (Sum.inr j : (barbellGraph n 2).E) = false := rfl

lemma mem_far {c : Bool} {e : (barbellGraph n 2).E} : e ∈ far n c ↔ isFar c e = true := by
  simp [far]

lemma card_far (c : Bool) : (far n c).card = n := by
  cases c
  · have : far n false = Finset.univ.image fun i : Fin n => (B i : (barbellGraph n 2).E) := by
      ext e; rcases e with (i | i) | j <;> simp [far, isFar]
    rw [this, Finset.card_image_of_injective _ (fun i j h => by simpa using h)]
    simp
  · have : far n true = Finset.univ.image fun i : Fin n => (A i : (barbellGraph n 2).E) := by
      ext e; rcases e with (i | i) | j <;> simp [far, isFar]
    rw [this, Finset.card_image_of_injective _ (fun i j h => by simpa using h)]
    simp

lemma S_not_far (c : Bool) (j : Fin 2) : S j ∉ far n c := by rw [mem_far]; simp

lemma start_of_far {c : Bool} {a : (barbellGraph n 2).Letter} (h : a.1 ∈ far n c) :
    (barbellGraph n 2).start a ≠ c := by
  obtain ⟨x | j, b⟩ := a
  · rw [mem_far, isFar_inl, bne_iff_ne] at h
    rwa [start_inl]
  · rw [mem_far, isFar_inr] at h
    exact absurd h (by simp)

/-- In a closed path at `c`, a far letter forces at least two stem letters. -/
lemma two_le_stems_of_far {c : Bool} {l : List (barbellGraph n 2).Letter}
    (hp : (barbellGraph n 2).IsPath c c l) {a : (barbellGraph n 2).Letter} (ha : a ∈ l)
    (hfar : a.1 ∈ far n c) : 2 ≤ stems l := by
  have h1 := stems_pos_of_mem hp a ha (start_of_far hfar)
  have h2 := stems_parity hp
  simp only [ite_true] at h2
  omega

variable {f}

/-- The number of far letters in the image of `e`. -/
def farCount (f : GraphMap (barbellGraph n 2)) (c : Bool) (e : (barbellGraph n 2).E) : ℕ :=
  ∑ t ∈ far n c, f.transitionMatrix e t

lemma farCount_eq_zero {c : Bool} (hc : ∀ e, (barbellGraph n 2).IsPath c c (f.emap e))
    {e : (barbellGraph n 2).E} (he : stems (f.emap e) = 0) : farCount f c e = 0 := by
  refine Finset.sum_eq_zero fun t ht => ?_
  by_contra h
  obtain ⟨a, ha, hat⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero h)
  have hat' : a.1 = t := by simpa using hat
  have := two_le_stems_of_far (hc e) ha (hat' ▸ ht)
  omega

/-- Row length: `|f(e)| ≥ 1 + (far letters) + [f(e) has a stem letter]`. -/
lemma length_ge {c : Bool} (hc : ∀ e, (barbellGraph n 2).IsPath c c (f.emap e))
    (e : (barbellGraph n 2).E) :
    1 + farCount f c e + (if stems (f.emap e) = 0 then 0 else 1) ≤ (f.emap e).length := by
  have hsplit : f.transitionMatrix e (S 0) + f.transitionMatrix e (S 1) + farCount f c e ≤
      (f.emap e).length := by
    rw [← rowSum_eq]
    have hdisj : Disjoint ({S 0, S 1} : Finset (barbellGraph n 2).E) (far n c) := by
      rw [Finset.disjoint_left]
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact S_not_far c _
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => f.transitionMatrix e t)
      (Finset.subset_univ ({S 0, S 1} ∪ far n c)) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj, Finset.sum_pair (by simp)] at this
    exact this
  rw [← stems_emap] at hsplit
  have hne : (f.emap e).length ≠ 0 := fun h => f.ne_nil e (List.eq_nil_of_length_eq_zero h)
  split_ifs with h
  · rw [farCount_eq_zero hc h]; omega
  · have h2 := stems_parity (hc e)
    simp only [ite_true] at h2
    omega

/-- Every column of an irreducible matrix has a positive entry. -/
lemma exists_pos_col (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (t : (barbellGraph n 2).E) : ∃ e, 0 < f.transitionMatrix e t := by
  obtain ⟨e, -, he⟩ :=
    Relation.TransGen.tail'_iff.mp ((isIrreducible_nat_iff_transGen _).mp hirr t t)
  exact ⟨e, he⟩

lemma sum_farCount (hirr : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (c : Bool) : n ≤ ∑ e, farCount f c e := by
  unfold farCount
  calc n = ∑ _t ∈ far n c, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, card_far]
    _ ≤ ∑ t ∈ far n c, ∑ e, f.transitionMatrix e t := Finset.sum_le_sum fun t _ => by
      obtain ⟨e, he⟩ := exists_pos_col hirr t
      exact le_trans he (Finset.single_le_sum (f := fun e => f.transitionMatrix e t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
    _ = _ := Finset.sum_comm

/-- The signed count of a letter with no occurrence is zero. -/
lemma signedMatrix_eq_zero {e t : (barbellGraph n 2).E} (h : f.transitionMatrix e t = 0) :
    f.signedMatrix e t = 0 := by
  have := ((barbellGraph n 2).signedVec_bound (f.emap e) t).1
  change (f.emap e).countP (fun a => a.1 = t) = 0 at h
  rw [h, Nat.cast_zero] at this
  exact abs_nonpos_iff.mp this

/-- A closed path through `S₁` and back through `S₀`, or around one far loop, as a cycle whose
coordinates on `K = {S₁} ∪ far` are those of a basis vector. -/
lemma exists_closed_path (c : Bool) {k : (barbellGraph n 2).E} (hk : k ∈ insert (S 1) (far n c)) :
    ∃ u l, (barbellGraph n 2).IsPath u u l ∧
      ∀ j ∈ insert (S 1) (far n c), (barbellGraph n 2).signedVec l j = if j = k then 1 else 0 := by
  rcases Finset.mem_insert.mp hk with rfl | hk
  · refine ⟨false, [(S 1, true), (S 0, false)], by simp [Graph.start, Graph.finish], ?_⟩
    intro j hj
    have hj0 : j ≠ S 0 := by
      rintro rfl
      rcases Finset.mem_insert.mp hj with h | h
      · simp at h
      · exact S_not_far c 0 h
    simp [Graph.signedVec, Pi.single_apply, hj0]
  · rcases k with x | j
    · refine ⟨x.isRight, [(Sum.inl x, true)], ⟨start_inl x true, finish_inl x true⟩, ?_⟩
      intro j _
      simp [Graph.signedVec, Pi.single_apply]
    · exact absurd hk (S_not_far c j)

/-- **Rank count.** For a homotopy equivalence collapsing both vertices to `c`, the images of at
least `n + 1` edges contain a stem letter. The map is onto `H₁`, whose quotient by the near loops
has rank `n + 1`, and images without stem letters lie in the span of the near loops. -/
lemma card_stemRows (hf : f.IsHomotopyEquiv) {c : Bool}
    (hc : ∀ e, (barbellGraph n 2).IsPath c c (f.emap e)) :
    n + 1 ≤ (Finset.univ.filter fun e => stems (f.emap e) ≠ 0).card := by
  classical
  set X := Finset.univ.filter fun e => stems (f.emap e) ≠ 0 with hX
  set K : Finset (barbellGraph n 2).E := insert (S 1) (far n c) with hKdef
  have hK : K.card = n + 1 := by rw [Finset.card_insert_of_notMem (S_not_far c 1), card_far]
  let v : (barbellGraph n 2).E → ((barbellGraph n 2).E → ℚ) :=
    fun e j => if j ∈ K then (f.signedMatrix e j : ℚ) else 0
  have hv0 : ∀ e ∉ X, v e = 0 := by
    intro e he
    have hst : stems (f.emap e) = 0 := by simpa [X] using he
    funext j
    simp only [v, Pi.zero_apply]
    split_ifs with hj
    · rw [signedMatrix_eq_zero, Int.cast_zero]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [stems_emap] at hst; omega
      · have := farCount_eq_zero hc hst
        exact Finset.sum_eq_zero_iff.mp this j hj
    · rfl
  have hspan : ∀ k ∈ K, (Pi.single k (1 : ℚ) : (barbellGraph n 2).E → ℚ) ∈
      Submodule.span ℚ ((X.image v : Finset _) : Set ((barbellGraph n 2).E → ℚ)) := by
    intro k hk
    obtain ⟨u, l, hl, hlk⟩ := exists_closed_path c hk
    have hcyc : (barbellGraph n 2).signedVec l ∈ (barbellGraph n 2).cycles := by
      change (barbellGraph n 2).boundary _ = 0
      rw [Graph.boundary_signedVec hl, sub_self]
    obtain ⟨z, -, hz⟩ := (f.cycles_bijOn hf).surjOn hcyc
    have hz' : z ᵥ* f.signedMatrix = (barbellGraph n 2).signedVec l := hz
    have key : ∑ e ∈ X, (z e : ℚ) • v e = Pi.single k 1 := by
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_subset (Finset.subset_univ X) (f := fun e => ((z e : ℚ) • v e) j)
        (fun e _ he => by simp only; rw [hv0 e he, smul_zero, Pi.zero_apply])]
      simp only [Pi.smul_apply, smul_eq_mul, v]
      split_ifs with hj
      · have h := congrFun hz' j
        simp only [Matrix.vecMul, dotProduct] at h
        rw [hlk j hj] at h
        have h' : ((∑ e, z e * f.signedMatrix e j : ℤ) : ℚ) = ((if j = k then 1 else 0 : ℤ) : ℚ) :=
          by rw [h]
        push_cast at h'
        rw [h', Pi.single_apply]
      · have hjk : j ≠ k := fun h => hj (h ▸ hk)
        simp [hjk]
    rw [← key]
    exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _
      (Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨e, he, rfl⟩))
  have hli : LinearIndependent ℚ
      (fun k : K => (Pi.single (k : (barbellGraph n 2).E) (1 : ℚ) : (barbellGraph n 2).E → ℚ)) := by
    have := (Pi.basisFun ℚ (barbellGraph n 2).E).linearIndependent.comp
      (Subtype.val : K → (barbellGraph n 2).E) Subtype.val_injective
    simpa [Function.comp_def] using this
  have h1 := finrank_span_eq_card hli
  have h2 : Submodule.span ℚ (Set.range
      (fun k : K => (Pi.single (k : (barbellGraph n 2).E) (1 : ℚ) : (barbellGraph n 2).E → ℚ))) ≤
      Submodule.span ℚ ((X.image v : Finset _) : Set ((barbellGraph n 2).E → ℚ)) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hspan k k.2)
  have h3 := Submodule.finrank_mono h2
  have h4 := finrank_span_finset_le_card (R := ℚ) (X.image v)
  have h5 := Finset.card_image_le (s := X) (f := v)
  rw [h1, Fintype.card_coe, hK] at h3
  exact h3.trans (h4.trans h5)

/-- In the collapsing case the entry sum is at least `3n + 2` plus the number of edges whose
image has a stem letter. -/
lemma entrySum_ge_card (hf : f.IsIrreducibleTrainTrack) {c : Bool}
    (hc : ∀ e, (barbellGraph n 2).IsPath c c (f.emap e)) :
    3 * n + 2 + (Finset.univ.filter fun e => stems (f.emap e) ≠ 0).card ≤
      matrixEntrySum f.transitionMatrix := by
  have hF := sum_farCount hf.irreducible c
  have hlen : ∑ e, (1 + farCount f c e + (if stems (f.emap e) = 0 then 0 else 1)) ≤
      ∑ e, (f.emap e).length := Finset.sum_le_sum fun e _ => length_ge hc e
  have hsum : matrixEntrySum f.transitionMatrix = ∑ e, (f.emap e).length := by
    unfold matrixEntrySum
    exact Finset.sum_congr rfl fun e _ => rowSum_eq f e
  have hcard : ∑ e : (barbellGraph n 2).E, (if stems (f.emap e) = 0 then 0 else 1) =
      (Finset.univ.filter fun e => stems (f.emap e) ≠ 0).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp_all
  have h1 : ∑ e, (1 + farCount f c e + (if stems (f.emap e) = 0 then 0 else 1)) =
      (2 * n + 2) + ∑ e, farCount f c e +
        (Finset.univ.filter fun e => stems (f.emap e) ≠ 0).card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard, Finset.sum_const,
      Finset.card_univ, card_E, smul_eq_mul, mul_one]
  omega

/-- In the collapsing case the entry sum is at least `4n + 3`. -/
lemma entrySum_ge (hf : f.IsIrreducibleTrainTrack) {c : Bool}
    (hc : ∀ e, (barbellGraph n 2).IsPath c c (f.emap e)) :
    4 * n + 3 ≤ matrixEntrySum f.transitionMatrix := by
  have := entrySum_ge_card hf hc
  have := card_stemRows hf.homotopyEquiv hc
  omega

end Two

/-! ## The root inequality `stretch2 n ^ (2n+2) ≤ 2n + 2` -/

section Real

lemma exp_lt : Real.exp (8 / 7) < 7 / 2 := by
  have h1 : Real.exp (8 / 7) ^ 7 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 8 < (7 / 2 : ℝ) ^ 7 := by
    have h := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    calc Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := pow_lt_pow_left₀ h h0.le (by norm_num)
      _ < (7 / 2 : ℝ) ^ 7 := by norm_num
  by_contra h
  have := pow_le_pow_left₀ (by norm_num) (not_lt.mp h) 7
  linarith

/-- For `n ≥ 2`, `stretch2 n ^ (2n+2) ≤ 2n + 2`. -/
lemma stretch2_pow_le (hn : 2 ≤ n) : stretch2 n ^ (2 * n + 2) ≤ 2 * n + 2 := by
  obtain ⟨hμ, hμm⟩ := stretch2_spec (n := n)
  set μ := stretch2 n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- `μ ≤ 3/2`
  have hμ32 : μ ≤ 3 / 2 := by
    by_contra h
    push Not at h
    have h1 : (3 / 2 : ℝ) ^ (2 * n) ≤ μ ^ (2 * n) := pow_le_pow_left₀ (by norm_num) h.le _
    have h2 : (3 / 2 : ℝ) ^ 4 ≤ (3 / 2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  -- `μ ≥ 1 + 2/(4n-1)`
  set r : ℝ := 1 + 2 / (4 * n - 1) with hr
  have h4n : (0 : ℝ) < 4 * n - 1 := by linarith
  have hr1 : 1 < r := by rw [hr]; have := div_pos (by norm_num : (0 : ℝ) < 2) h4n; linarith
  have hrpow : r ^ (2 * n) * (r - 1) ≤ 1 := by
    have h1 : r ^ (2 * n) ≤ Real.exp (2 / (4 * n - 1)) ^ (2 * n) :=
      pow_le_pow_left₀ (by linarith) (by rw [hr, add_comm]; exact Real.add_one_le_exp _) _
    rw [← Real.exp_nat_mul] at h1
    have h2 : ((2 * n : ℕ) : ℝ) * (2 / (4 * n - 1)) ≤ 8 / 7 := by
      push_cast
      rw [mul_div_assoc', div_le_div_iff₀ h4n (by norm_num)]
      linarith
    have h3 := (Real.exp_le_exp.mpr h2).trans exp_lt.le
    have h5 : r - 1 = 2 / (4 * n - 1) := by rw [hr]; ring
    rw [h5]
    calc r ^ (2 * n) * (2 / (4 * n - 1)) ≤ 7 / 2 * (2 / (4 * n - 1)) :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
      _ = 7 / (4 * n - 1) := by ring
      _ ≤ 1 := by rw [div_le_one h4n]; linarith
  have hμr : r ≤ μ := by
    by_contra h
    push Not at h
    have h1 : μ ^ (2 * n) ≤ r ^ (2 * n) := pow_le_pow_left₀ (by linarith) h.le _
    have h2 : 0 < μ ^ (2 * n) := by positivity
    have h3 : μ - 1 < r - 1 := by linarith
    have : μ ^ (2 * n) * (μ - 1) < r ^ (2 * n) * (r - 1) := by
      calc μ ^ (2 * n) * (μ - 1) < μ ^ (2 * n) * (r - 1) := mul_lt_mul_of_pos_left h3 h2
        _ ≤ r ^ (2 * n) * (r - 1) := mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  -- `t = μ^(2n) = 1/(μ - 1) ≤ (4n - 1)/2`
  have ht : μ ^ (2 * n) ≤ (4 * n - 1) / 2 := by
    have h1 : 2 / (4 * n - 1) ≤ μ - 1 := by rw [hr] at hμr; linarith
    have h2 : 0 < μ - 1 := by linarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h3 : μ ^ (2 * n) * (2 / (4 * n - 1)) ≤ 1 := by
      calc _ ≤ μ ^ (2 * n) * (μ - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := hμm
    rw [mul_div_assoc', div_le_one h4n] at h3
    linarith
  have hsplit : μ ^ (2 * n + 2) = μ ^ (2 * n) + 2 + (μ - 1) := by
    have : μ ^ (2 * n + 2) = μ ^ (2 * n) * (1 + (μ - 1)) ^ 2 := by ring
    rw [this]
    nlinarith [hμm]
  rw [hsplit]
  linarith

end Real

/-! ## One loop on each side -/

lemma closed_of_collapse (f : GraphMap (barbellGraph n 2)) (hφ : f.vmap false = f.vmap true)
    (e : (barbellGraph n 2).E) :
    (barbellGraph n 2).IsPath (f.vmap false) (f.vmap false) (f.emap e) := by
  have hv : ∀ b, f.vmap b = f.vmap false := fun b => by cases b <;> simp [hφ]
  have := f.isPath e
  rwa [hv, hv (Graph.tgt _ e)] at this


section One

/-- The loop at `c` when `n = 1`. -/
def nearL (c : Bool) : (barbellGraph 1 2).E := Sum.inl (if c then Sum.inr 0 else Sum.inl 0)
/-- The loop away from `c` when `n = 1`. -/
def farF (c : Bool) : (barbellGraph 1 2).E := Sum.inl (if c then Sum.inl 0 else Sum.inr 0)

lemma edge_cases (c : Bool) (e : (barbellGraph 1 2).E) :
    e = nearL c ∨ e = farF c ∨ e = S 0 ∨ e = S 1 := by
  rcases e with (i | i) | j
  · fin_cases i; cases c <;> simp [nearL, farF]
  · fin_cases i; cases c <;> simp [nearL, farF]
  · fin_cases j <;> simp

lemma sum_four (c : Bool) {M : Type*} [AddCommMonoid M] (g : (barbellGraph 1 2).E → M) :
    ∑ t, g t = g (nearL c) + g (farF c) + g (S 0) + g (S 1) := by
  cases c <;> simp [Fintype.sum_sum_type, nearL, farF, add_comm, add_left_comm, add_assoc]

lemma nearL_ne_farF (c : Bool) : nearL c ≠ farF c := by cases c <;> simp [nearL, farF]
lemma nearL_ne_S (c : Bool) (j : Fin 2) : nearL c ≠ S j := by cases c <;> simp [nearL, farF]
lemma farF_ne_S (c : Bool) (j : Fin 2) : farF c ≠ S j := by cases c <;> simp [nearL, farF]

lemma farF_mem (c : Bool) : farF c ∈ far 1 c := by rw [mem_far]; cases c <;> rfl

variable {f : GraphMap (barbellGraph 1 2)}

/-- A row without stem letters is a power of the near loop. -/
lemma eq_zero_of_noStem {c : Bool} (hc : ∀ e, (barbellGraph 1 2).IsPath c c (f.emap e))
    {e : (barbellGraph 1 2).E} (he : stems (f.emap e) = 0) {t : (barbellGraph 1 2).E}
    (ht : t ≠ nearL c) : f.transitionMatrix e t = 0 := by
  rcases edge_cases c t with rfl | rfl | rfl | rfl
  · exact absurd rfl ht
  · exact Finset.sum_eq_zero_iff.mp (farCount_eq_zero hc he) _ (farF_mem c)
  · rw [stems_emap] at he; omega
  · rw [stems_emap] at he; omega

lemma one_le_of_noStem {c : Bool} (hc : ∀ e, (barbellGraph 1 2).IsPath c c (f.emap e))
    {e : (barbellGraph 1 2).E} (he : stems (f.emap e) = 0) :
    1 ≤ f.transitionMatrix e (nearL c) := by
  have h := rowSum_eq f e
  rw [Finset.sum_eq_single (nearL c) (fun t _ ht => eq_zero_of_noStem hc he ht)
    (fun h => absurd (Finset.mem_univ _) h)] at h
  rw [h]
  exact Nat.pos_of_ne_zero fun h' => f.ne_nil e (List.eq_nil_of_length_eq_zero h')

lemma eq_of_transGen_closed {ι : Type*} {A : Matrix ι ι ℕ} {L t : ι}
    (hL : ∀ t, 0 < A L t → t = L) (h : Relation.TransGen (fun a b => 0 < A a b) L t) : t = L := by
  induction h with
  | single h => exact hL _ h
  | tail _ hbc ih => subst ih; exact hL _ hbc

/-- A diagonal entry `≥ 2` forces Perron root `≥ 2`. -/
lemma two_le_perronRoot_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (i : ι) (h : 2 ≤ A i i) :
    2 ≤ perronRoot A hA := by
  refine le_perronRoot_of_le_mulVec A hA (Pi.single i 1) 2
    (fun j => by by_cases hj : j = i <;> simp [Pi.single_apply, hj]) i (by simp) fun j => ?_
  simp only [mulVec, dotProduct, map_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hj : j = i
  · subst hj; simp only [if_true]; exact_mod_cast h
  · simp [hj]

/-- The arithmetic of the case `S_j ∈ X`. -/
lemma one_ineq_stem {μ : ℝ} (hμ : 1 < μ) (hμ32 : μ ≤ 3 / 2) {φL φx a c d : ℕ}
    (hφ : 1 ≤ φL + φx) (ha : 1 ≤ a) (hd : 1 ≤ d) (hac : 2 ≤ a + c) :
    μ ^ 2 + 1 ≤ μ * ((φL : ℝ) + c) + a * ((φx : ℝ) + d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have hφL := h0 φL; have hφx := h0 φx; have hc0 := h0 c
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · have ha1 : a = 1 := by omega
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    subst ha1
    rcases Nat.eq_zero_or_pos φL with h | h
    · have : (1 : ℝ) ≤ φx := by exact_mod_cast (by omega : 1 ≤ φx)
      rw [h]; push_cast; nlinarith
    · have : (1 : ℝ) ≤ φL := by exact_mod_cast h
      push_cast; nlinarith
  · have ha2' : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    rcases Nat.eq_zero_or_pos φx with h | h
    · have : (1 : ℝ) ≤ φL := by exact_mod_cast (by omega : 1 ≤ φL)
      rw [h]; push_cast; nlinarith
    · have : (1 : ℝ) ≤ φx := by exact_mod_cast h
      nlinarith

/-- From `μ² + 1 ≤ μ P + a Q` to the root inequality `μ ≤ μ⁻¹ P + μ⁻² Q a`. -/
lemma one_ineq {μ : ℝ} (hμ : 1 < μ) (hμm : μ ^ 2 * (μ - 1) = 1) {P Q a : ℝ}
    (h : μ ^ 2 + 1 ≤ μ * P + a * Q) : μ ≤ μ⁻¹ * P + μ⁻¹ ^ 2 * Q * a := by
  have hμ0 : 0 < μ := by linarith
  have : μ⁻¹ * P + μ⁻¹ ^ 2 * Q * a = (μ * P + a * Q) / μ ^ 2 := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith

/-- **`n = 1`, collapsing case.** -/
theorem lower_one_collapse (hf : f.IsIrreducibleTrainTrack) (hφ : f.vmap false = f.vmap true) :
    stretch2 1 ≤ f.stretchFactor hf := by
  obtain ⟨hμ, hμm⟩ := stretch2_spec (n := 1)
  set μ := stretch2 1
  rw [show 2 * 1 = 2 from rfl] at hμm
  have hμ32 : μ ≤ 3 / 2 := by
    by_contra h
    push Not at h
    have h1 : (9 / 4 : ℝ) < μ ^ 2 := by nlinarith
    nlinarith
  have hc := closed_of_collapse f hφ
  set c := f.vmap false
  have hirr := hf.irreducible
  have hT := (isIrreducible_nat_iff_transGen f.transitionMatrix).mp hirr
  unfold GraphMap.stretchFactor
  have hρ0 : 0 ≤ perronRoot f.transitionMatrix hirr := by linarith [hf.expanding]
  set X := Finset.univ.filter fun e => stems (f.emap e) ≠ 0 with hX
  have hX2 := card_stemRows hf.homotopyEquiv hc
  rw [← hX] at hX2
  by_cases h3 : 3 ≤ X.card
  · have hS := entrySum_ge_card hf hc
    rw [← hX] at hS
    have hHS := Ham_Song f.transitionMatrix hirr
    rw [card_E] at hHS
    have hS' : (8 : ℝ) ≤ matrixEntrySum f.transitionMatrix := by exact_mod_cast (by omega : 8 ≤ matrixEntrySum f.transitionMatrix)
    have h5 : (5 : ℝ) ≤ perronRoot f.transitionMatrix hirr ^ 4 := by push_cast at hHS; linarith
    have hμ4 : μ ^ 4 ≤ 5 := by nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hρ0 (hμ4.trans h5)
  have hXc : X.card = 2 := by omega
  set L := nearL c with hLdef
  have hmemX : ∀ v, v ∈ X ↔ stems (f.emap v) ≠ 0 := fun v => by simp [X]
  have hLX : L ∈ X := by
    by_contra hL
    have hst : stems (f.emap L) = 0 := by simpa [hmemX] using hL
    have := eq_of_transGen_closed (A := f.transitionMatrix)
      (fun t ht => by
        by_contra h
        exact absurd (eq_zero_of_noStem hc hst h) ht.ne') (hT L (farF c))
    exact nearL_ne_farF c this.symm
  obtain ⟨x, hxL, hXeq⟩ : ∃ x, x ≠ L ∧ X = {L, x} := by
    obtain ⟨a, b, hab, hXab⟩ := Finset.card_eq_two.mp hXc
    rw [hXab] at hLX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hLX
    rcases hLX with h | h
    · exact ⟨b, h ▸ hab.symm, by rw [hXab, h]⟩
    · exact ⟨a, h ▸ hab, by rw [hXab, h, Finset.pair_comm]⟩
  have hnotX : ∀ v, v ≠ L → v ≠ x → stems (f.emap v) = 0 := by
    intro v h1 h2
    have : v ∉ X := by rw [hXeq]; simp [h1, h2]
    simpa [hmemX] using this
  have hxX : stems (f.emap x) ≠ 0 := (hmemX x).mp (by rw [hXeq]; simp)
  have hLX' : stems (f.emap L) ≠ 0 := (hmemX L).mp hLX
  have h2st : ∀ v, stems (f.emap v) ≠ 0 → 2 ≤ f.transitionMatrix v (S 0) + f.transitionMatrix v (S 1) := by
    intro v hv
    rw [← stems_emap]
    have := stems_parity (hc v)
    simp only [ite_true] at this
    omega
  have hLx : 0 < f.transitionMatrix L x := by
    obtain ⟨r, hr, u, hu, hru⟩ := Walks.exists_exit (R := Finset.univ.erase x) (hT L x)
      (by simp [hxL.symm]) (by simp)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hr hu
    rw [hu] at hru
    by_cases hrL : r = L
    · rw [← hrL]; exact hru
    · exact absurd (eq_zero_of_noStem hc (hnotX r hrL hr) hxL) hru.ne'
  have hFcol : 1 ≤ f.transitionMatrix L (farF c) + f.transitionMatrix x (farF c) := by
    obtain ⟨e, he⟩ := exists_pos_col hirr (farF c)
    by_cases heL : e = L
    · rw [heL] at he; omega
    by_cases hex : e = x
    · rw [hex] at he; omega
    exact absurd (eq_zero_of_noStem hc (hnotX e heL hex) (nearL_ne_farF c).symm) he.ne'
  by_cases hxx : 2 ≤ f.transitionMatrix x x
  · have := two_le_perronRoot_of_diag f.transitionMatrix hirr x hxx
    linarith
  -- the test vector
  have hμ0 : 0 < μ := by linarith
  set σ := μ⁻¹ with hσ
  have hσ0 : 0 < σ := inv_pos.mpr hμ0
  have hσ1 : σ ≤ 1 := inv_le_one_of_one_le₀ hμ.le
  have hμσ : μ * σ = 1 := mul_inv_cancel₀ hμ0.ne'
  set R : (barbellGraph 1 2).E → ℝ := fun i => ∑ t, (f.transitionMatrix i t : ℝ) with hR
  set Q : ℝ := R x - f.transitionMatrix x L - f.transitionMatrix x x with hQ
  set w : ℝ := σ ^ 2 * Q with hw
  set u : (barbellGraph 1 2).E → ℝ := fun t => if t = L then 1 else if t = x then w else σ
    with hu
  have hdecomp : ∀ i, ((f.transitionMatrix.map (Nat.cast : ℕ → ℝ)) *ᵥ u) i =
      σ * R i + (1 - σ) * f.transitionMatrix i L + (w - σ) * f.transitionMatrix i x := by
    intro i
    simp only [mulVec, dotProduct, map_apply]
    have h1 : ∀ t, (f.transitionMatrix i t : ℝ) * u t = σ * f.transitionMatrix i t + (f.transitionMatrix i t : ℝ) * (u t - σ) := fun t => by ring
    have huL : u L = 1 := by simp [u]
    have hux : u x = w := by simp [u, hxL]
    have h2 : ∑ t, (f.transitionMatrix i t : ℝ) * (u t - σ) =
        (f.transitionMatrix i L : ℝ) * (u L - σ) + (f.transitionMatrix i x : ℝ) * (u x - σ) := by
      refine Finset.sum_eq_add L x hxL.symm (fun t _ ht => ?_) (by simp) (by simp)
      have : u t = σ := by simp only [u]; rw [if_neg ht.1, if_neg ht.2]
      rw [this, sub_self, mul_zero]
    rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_add_distrib, ← Finset.mul_sum, h2,
      huL, hux]
    ring
  -- `Q ≥ 0` and the root inequality, by the identity of `x`
  have hRx := sum_four c (fun t => (f.transitionMatrix x t : ℝ))
  have hRL := sum_four c (fun t => (f.transitionMatrix L t : ℝ))
  have hcast2 : ∀ v, stems (f.emap v) ≠ 0 → (2 : ℝ) ≤ (f.transitionMatrix v (S 0) : ℝ) + f.transitionMatrix v (S 1) :=
    fun v hv => by exact_mod_cast h2st v hv
  have hLx' : (1 : ℝ) ≤ f.transitionMatrix L x := by exact_mod_cast hLx
  have key : 0 ≤ Q ∧ μ ≤ σ * (R L - f.transitionMatrix L L - f.transitionMatrix L x) + σ ^ 2 * Q * f.transitionMatrix L x := by
    have h0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
    rcases edge_cases c x with hx | hx | hx | hx
    · exact absurd hx hxL
    · -- `x` is the far loop
      have hQ' : Q = f.transitionMatrix x (S 0) + f.transitionMatrix x (S 1) := by
        simp only [hQ, R, hRx, ← hx, hLdef]
        rw [hx]; ring
      have hP' : R L - f.transitionMatrix L L - f.transitionMatrix L x = f.transitionMatrix L (S 0) + f.transitionMatrix L (S 1) := by
        simp only [R, hRL, ← hLdef]; rw [hx]; ring
      have hQ2 := hcast2 x hxX
      refine ⟨by rw [hQ']; linarith, ?_⟩
      rw [hP', hQ']
      refine one_ineq hμ hμm ?_
      have := hcast2 L hLX'
      nlinarith
    · -- `x = S 0`
      have hQ' : Q = f.transitionMatrix x (farF c) + f.transitionMatrix x (S 1) := by
        simp only [hQ, R, hRx, ← hLdef]; rw [hx]; ring
      have hP' : R L - f.transitionMatrix L L - f.transitionMatrix L x =
          f.transitionMatrix L (farF c) + f.transitionMatrix L (S 1) := by
        simp only [R, hRL, ← hLdef]; rw [hx]; ring
      have hxS := h2st x hxX
      have hLS := h2st L hLX'
      rw [hx] at hxS hxx hLx hFcol
      refine ⟨by rw [hQ']; positivity, ?_⟩
      rw [hP', hQ', hx]
      refine one_ineq hμ hμm ?_
      have := one_ineq_stem hμ hμ32 (φL := f.transitionMatrix L (farF c))
        (φx := f.transitionMatrix (S 0) (farF c)) (a := f.transitionMatrix L (S 0))
        (c := f.transitionMatrix L (S 1)) (d := f.transitionMatrix (S 0) (S 1))
        hFcol hLx (by omega) (by omega)
      linarith
    · -- `x = S 1`
      have hQ' : Q = f.transitionMatrix x (farF c) + f.transitionMatrix x (S 0) := by
        simp only [hQ, R, hRx, ← hLdef]; rw [hx]; ring
      have hP' : R L - f.transitionMatrix L L - f.transitionMatrix L x =
          f.transitionMatrix L (farF c) + f.transitionMatrix L (S 0) := by
        simp only [R, hRL, ← hLdef]; rw [hx]; ring
      have hxS := h2st x hxX
      have hLS := h2st L hLX'
      rw [hx] at hxS hxx hLx hFcol
      refine ⟨by rw [hQ']; positivity, ?_⟩
      rw [hP', hQ', hx]
      refine one_ineq hμ hμm ?_
      have := one_ineq_stem hμ hμ32 (φL := f.transitionMatrix L (farF c))
        (φx := f.transitionMatrix (S 1) (farF c)) (a := f.transitionMatrix L (S 1))
        (c := f.transitionMatrix L (S 0)) (d := f.transitionMatrix (S 1) (S 0))
        hFcol hLx (by omega) (by omega)
      linarith
  -- the Collatz–Wielandt bound
  have hwnn : 0 ≤ w := mul_nonneg (by positivity) key.1
  have hunn : ∀ t, 0 ≤ u t := fun t => by
    simp only [u]; split_ifs
    · norm_num
    · exact hwnn
    · exact hσ0.le
  refine le_perronRoot_of_le_mulVec f.transitionMatrix hirr u μ hunn L (by simp [u]) fun i => ?_
  rw [hdecomp i]
  by_cases hiL : i = L
  · rw [hiL]
    have huL : u L = 1 := by simp [u]
    rw [huL, mul_one]
    have h0 : (0 : ℝ) ≤ f.transitionMatrix L L := Nat.cast_nonneg _
    have := key.2
    rw [hw]
    nlinarith
  by_cases hix : i = x
  · rw [hix]
    have hux : u x = w := by simp [u, hxL]
    rw [hux]
    have h0 : (0 : ℝ) ≤ f.transitionMatrix x L := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ f.transitionMatrix x x := Nat.cast_nonneg _
    have h2 : μ * w = σ * Q := by rw [hw, ← mul_assoc, sq, ← mul_assoc, hμσ, one_mul]
    rw [h2, hQ]
    nlinarith
  · have hst := hnotX i hiL hix
    have hui : u i = σ := by simp [u, hiL, hix]
    rw [hui, hμσ]
    have hix0 : f.transitionMatrix i x = 0 := eq_zero_of_noStem hc hst hxL
    have hRi : R i = f.transitionMatrix i L := by
      simp only [R]
      rw [Finset.sum_eq_single L (fun t _ ht => by rw [eq_zero_of_noStem hc hst ht]; simp)
        (fun h => absurd (Finset.mem_univ _) h)]
    have h1 : (1 : ℝ) ≤ f.transitionMatrix i L := by exact_mod_cast one_le_of_noStem hc hst
    rw [hRi, hix0]
    push_cast
    nlinarith

end One

/-! ## The lower bound -/

section Lower

variable (f : GraphMap (barbellGraph n 2))

/-- **Collapsing case**, `n ≥ 2`: Ham–Song with entry sum `≥ 4n + 3`. -/
theorem lower_of_collapse (hn : 2 ≤ n) (hf : f.IsIrreducibleTrainTrack)
    (hφ : f.vmap false = f.vmap true) : stretch2 n ≤ f.stretchFactor hf := by
  have hS := entrySum_ge hf (closed_of_collapse f hφ)
  have hHS := Ham_Song f.transitionMatrix hf.irreducible
  rw [card_E] at hHS
  have hS' : (4 * n + 3 : ℝ) ≤ matrixEntrySum f.transitionMatrix := by exact_mod_cast hS
  have hlam : (2 * n + 2 : ℝ) ≤ f.stretchFactor hf ^ (2 * n + 2) := by
    unfold GraphMap.stretchFactor
    push_cast at hHS
    linarith
  have hμ := stretch2_pow_le hn
  have hl0 : 0 ≤ f.stretchFactor hf := by
    unfold GraphMap.stretchFactor; linarith [hf.expanding]
  exact le_of_pow_le_pow_left₀ (by omega) hl0 (hμ.trans hlam)

/-- **Lower bound.** Every irreducible train track map of `barbell2 n` (`n ≥ 1`) has stretch factor
at least `stretch2 n`, the root `> 1` of `x^(2n) (x - 1) = 1`. -/
theorem barbell2_lower (hn : 1 ≤ n) (hf : f.IsIrreducibleTrainTrack) :
    stretch2 n ≤ f.stretchFactor hf := by
  by_cases hφ : f.vmap false = f.vmap true
  · rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact lower_one_collapse hf hφ
    · exact lower_of_collapse f h hf hφ
  · exact lower_of_perm f hn hf hφ

end Lower

/-- **The barbell2 theorem (problem statement).** For `1 ≤ n`, some irreducible train track map of
`barbell2 n = n(0-0) 0-1 0-1 n(1-1)` has stretch factor `stretch2 n` (the root `> 1` of
`x^(2n+1) - x^(2n) - 1`), and no irreducible train track map of `barbell2 n` has a smaller one. -/
theorem barbell2_min_stretchFactor (hn : 1 ≤ n) :
    (∃ (f : GraphMap (barbellGraph n 2)) (hf : f.IsIrreducibleTrainTrack),
        f.stretchFactor hf = stretch2 n) ∧
      ∀ (g : GraphMap (barbellGraph n 2)) (hg : g.IsIrreducibleTrainTrack),
        stretch2 n ≤ g.stretchFactor hg :=
  ⟨barbell2_upper hn, fun g hg => barbell2_lower g hn hg⟩

end Barbell
