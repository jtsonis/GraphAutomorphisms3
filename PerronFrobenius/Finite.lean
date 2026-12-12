import PerronFrobenius.Irreducible

open Matrix

/-!
# Finitely many Perron roots below a bound

The termination step in the proof of Bestvina–Handel's Theorem 1.7: the transition matrices of the
topological representatives considered there have bounded size, and below any constant `K` they
have only finitely many Perron roots, so a strictly decreasing sequence of Perron roots must stop.

## Main results

* `reach_pow_pos` : for an irreducible `ℕ`-matrix `M` on `ι`, every entry of `(1 + M) ^ card ι`
  is positive (a walk between any two indices of length at most `card ι`, padded with loops).
* `entry_le_of_perronRoot` : every entry of `M` is at most `ρ * (1 + ρ) ^ card ι`, `ρ` the Perron
  root.
* `finite_perronRoots` : for each `ι` and `K`, the Perron roots `≤ K` of irreducible `ℕ`-matrices
  on `ι` form a finite set.
* `finite_perronRoots_card` : the same uniformly over all index types of cardinality `m`.
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Reachability within `card ι` steps -/

namespace PerronFinite

section Reach

variable (M : Matrix ι ι ℕ)

/-- The indices reached from `i` by a walk of length `l` in `1 + M` (equivalently, of length at
most `l` in `M`). -/
def reachSet (i : ι) (l : ℕ) : Finset ι := Finset.univ.filter fun j => 0 < ((1 + M) ^ l) i j

lemma mem_reachSet {i j : ι} {l : ℕ} : j ∈ reachSet M i l ↔ 0 < ((1 + M) ^ l) i j := by
  simp [reachSet]

lemma pow_succ_pos_iff {i j : ι} {l : ℕ} :
    0 < ((1 + M) ^ (l + 1)) i j ↔ ∃ r, 0 < ((1 + M) ^ l) i r ∧ 0 < (1 + M) r j := by
  rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_and, Nat.pos_iff_ne_zero,
    mul_ne_zero_iff]

omit [Fintype ι] in
lemma one_add_diag_pos (r : ι) : 0 < (1 + M) r r := by
  simp [Matrix.add_apply, Matrix.one_apply_eq]

lemma reachSet_mono (i : ι) (l : ℕ) : reachSet M i l ⊆ reachSet M i (l + 1) := by
  intro j hj
  rw [mem_reachSet] at hj ⊢
  exact (pow_succ_pos_iff M).mpr ⟨j, hj, one_add_diag_pos M j⟩

lemma reachSet_succ_eq_of_eq {i : ι} {l : ℕ} (h : reachSet M i l = reachSet M i (l + 1)) :
    reachSet M i (l + 1) = reachSet M i (l + 2) := by
  refine Finset.Subset.antisymm (reachSet_mono M i _) fun j hj => ?_
  rw [mem_reachSet, pow_succ_pos_iff] at hj
  obtain ⟨r, hr, hrj⟩ := hj
  have hr' : r ∈ reachSet M i l := h ▸ (mem_reachSet M).mpr hr
  rw [mem_reachSet] at hr' ⊢
  exact (pow_succ_pos_iff M).mpr ⟨r, hr', hrj⟩

lemma reachSet_eq_of_eq {i : ι} {l : ℕ} (h : reachSet M i l = reachSet M i (l + 1)) :
    ∀ k, reachSet M i l = reachSet M i (l + k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih]
    have h' : ∀ t, reachSet M i (l + t) = reachSet M i (l + t + 1) := by
      intro t
      induction t with
      | zero => exact h
      | succ t iht => exact reachSet_succ_eq_of_eq M iht
    exact h' k

/-- Until it stabilizes, the reach set grows by at least one element per step. -/
lemma card_reachSet_ge (i : ι) :
    ∀ l, (∀ t < l, reachSet M i t ≠ reachSet M i (t + 1)) → l + 1 ≤ (reachSet M i l).card := by
  intro l
  induction l with
  | zero =>
    intro _
    have : i ∈ reachSet M i 0 := by simp [mem_reachSet]
    exact Finset.card_pos.mpr ⟨i, this⟩
  | succ l ih =>
    intro h
    have h1 := ih fun t ht => h t (by omega)
    have h2 : reachSet M i l ⊂ reachSet M i (l + 1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨reachSet_mono M i l, h l (by omega)⟩
    have := Finset.card_lt_card h2
    omega

/-- The reach set is stable from step `card ι` on. -/
lemma reachSet_card_eq (i : ι) (k : ℕ) :
    reachSet M i (Fintype.card ι) = reachSet M i (Fintype.card ι + k) := by
  by_cases hs : ∃ t < Fintype.card ι, reachSet M i t = reachSet M i (t + 1)
  · obtain ⟨t, ht, heq⟩ := hs
    have e1 := reachSet_eq_of_eq M heq (Fintype.card ι - t)
    have e2 := reachSet_eq_of_eq M heq (Fintype.card ι - t + k)
    rw [show t + (Fintype.card ι - t) = Fintype.card ι by omega] at e1
    rw [show t + (Fintype.card ι - t + k) = Fintype.card ι + k by omega] at e2
    rw [← e1, e2]
  · push Not at hs
    have := card_reachSet_ge M i _ hs
    have := Finset.card_le_univ (reachSet M i (Fintype.card ι))
    omega

/-- Entrywise, `M ^ k ≤ (1 + M) ^ k`. -/
lemma pow_le_one_add_pow (k : ℕ) (i j : ι) : (M ^ k) i j ≤ ((1 + M) ^ k) i j := by
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul (ih r) ?_
    simp [Matrix.add_apply]

/-- For an irreducible `ℕ`-matrix, every entry of `(1 + M) ^ card ι` is positive. -/
theorem reach_pow_pos (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (i j : ι) :
    0 < ((1 + M) ^ Fintype.card ι) i j := by
  obtain ⟨k, -, hk⟩ := (isIrreducible_nat_iff M).mp hM i j
  have hj : j ∈ reachSet M i k := (mem_reachSet M).mpr (lt_of_lt_of_le hk (pow_le_one_add_pow M k i j))
  have hmono : ∀ a b, a ≤ b → reachSet M i a ⊆ reachSet M i b := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction c with
    | zero => exact le_rfl
    | succ c ihc => exact (ihc (by omega)).trans (reachSet_mono M i _)
  have : j ∈ reachSet M i (Fintype.card ι) := by
    rcases le_total k (Fintype.card ι) with hle | hle
    · exact hmono _ _ hle hj
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [reachSet_card_eq M i c]; exact hj
  exact (mem_reachSet M).mp this

end Reach

end PerronFinite

open PerronFinite

/-! ## Entries are bounded by the Perron root -/

section Bound

variable [Nonempty ι]

/-- Every entry of an irreducible `ℕ`-matrix is at most `ρ * (1 + ρ) ^ card ι`. -/
theorem entry_le_of_perronRoot (M : Matrix ι ι ℕ) (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (i j : ι) : (M i j : ℝ) ≤ perronRoot M hM * (1 + perronRoot M hM) ^ Fintype.card ι := by
  obtain ⟨v, -, hρ, hv, -, hMv, -⟩ := perronRoot_spec M hM
  set ρ := perronRoot M hM
  set A : Matrix ι ι ℝ := M.map (Nat.cast : ℕ → ℝ)
  have hAv : ∀ r, (A *ᵥ v) r = ρ * v r := fun r => by
    rw [hMv]; simp [Pi.smul_apply, smul_eq_mul]
  -- `(1 + A) ^ k *ᵥ v = (1 + ρ) ^ k • v`
  have hBv : ∀ k : ℕ, ((1 + A) ^ k) *ᵥ v = (1 + ρ) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hMv,
        Matrix.mulVec_add, Matrix.mulVec_smul, ih, pow_succ]
      ext r; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- `v i ≤ (1 + ρ) ^ m * v j`
  have hcast : ((1 + A) ^ Fintype.card ι) = ((1 + M) ^ Fintype.card ι).map (Nat.cast : ℕ → ℝ) := by
    rw [← map_cast_pow]
    congr 1
    ext a b
    simp [A, Matrix.add_apply, Matrix.one_apply]
  have hvi : v i ≤ (1 + ρ) ^ Fintype.card ι * v j := by
    have h1 := congrFun (hBv (Fintype.card ι)) j
    rw [hcast, Matrix.mulVec, dotProduct] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at h1
    have hpos := reach_pow_pos M hM j i
    have hle : (((1 + M) ^ Fintype.card ι) j i : ℝ) * v i ≤
        ∑ x, (((1 + M) ^ Fintype.card ι) j x : ℝ) * v x :=
      Finset.single_le_sum (f := fun x => (((1 + M) ^ Fintype.card ι) j x : ℝ) * v x)
        (fun x _ => mul_nonneg (Nat.cast_nonneg _) (hv x).le) (Finset.mem_univ i)
    have hge : v i ≤ (((1 + M) ^ Fintype.card ι) j i : ℝ) * v i :=
      le_mul_of_one_le_left (hv i).le (by exact_mod_cast hpos)
    linarith
  -- `M i j * v j ≤ ρ * v i`
  have hMij : (M i j : ℝ) * v j ≤ ρ * v i := by
    have h1 := hAv i
    rw [Matrix.mulVec, dotProduct] at h1
    have hle : (A i j) * v j ≤ ∑ x, A i x * v x :=
      Finset.single_le_sum (f := fun x => A i x * v x)
        (fun x _ => mul_nonneg (by simp [A]) (hv x).le) (Finset.mem_univ j)
    simp only [A, Matrix.map_apply] at hle h1
    linarith
  have hvj0 := hv j
  rw [← mul_le_mul_iff_of_pos_right hvj0]
  calc (M i j : ℝ) * v j ≤ ρ * v i := hMij
    _ ≤ ρ * ((1 + ρ) ^ Fintype.card ι * v j) := mul_le_mul_of_nonneg_left hvi hρ.le
    _ = ρ * (1 + ρ) ^ Fintype.card ι * v j := by ring

end Bound

/-! ## Finitely many Perron roots below a bound -/

section Finite

omit [DecidableEq ι] in
/-- Matrices with entries bounded by `N` form a finite set. -/
lemma finite_bounded_matrices (N : ℕ) : {M : Matrix ι ι ℕ | ∀ i j, M i j ≤ N}.Finite := by
  refine (Set.finite_range (fun (F : ι → ι → Fin (N + 1)) => (fun i j => (F i j : ℕ) :
    Matrix ι ι ℕ))).subset fun M hM => ⟨fun i j => ⟨M i j, Nat.lt_succ_of_le (hM i j)⟩, ?_⟩
  ext i j; rfl

variable [Nonempty ι]

/-- **Finitely many Perron roots below `K`.** For each index type `ι` and each `K`, the Perron
roots `≤ K` of irreducible `ℕ`-matrices on `ι` form a finite set. -/
theorem finite_perronRoots (K : ℝ) :
    {r : ℝ | ∃ (M : Matrix ι ι ℕ) (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible),
      perronRoot M hM = r ∧ r ≤ K}.Finite := by
  classical
  set N : ℕ := ⌊K * (1 + K) ^ Fintype.card ι⌋₊
  let g : Matrix ι ι ℕ → ℝ := fun M =>
    if hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible then perronRoot M hM else 0
  refine ((finite_bounded_matrices N).image g).subset ?_
  rintro r ⟨M, hM, rfl, hK⟩
  refine ⟨M, fun i j => ?_, by simp [g, hM]⟩
  obtain ⟨-, -, hρ, -⟩ := perronRoot_spec M hM
  have h1 := entry_le_of_perronRoot M hM i j
  have h2 : perronRoot M hM * (1 + perronRoot M hM) ^ Fintype.card ι ≤
      K * (1 + K) ^ Fintype.card ι :=
    mul_le_mul hK (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (by linarith)
  exact Nat.le_floor (h1.trans h2)

end Finite

/-! ## Uniformly over index types of a given cardinality -/

section Reindex

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]

omit [Nonempty ι] [Nonempty κ] in
/-- Irreducibility is preserved by relabelling the indices. -/
lemma isIrreducible_reindex (e : ι ≃ κ) {M : Matrix ι ι ℕ}
    (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    ((Matrix.reindex e e M).map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [isIrreducible_nat_iff] at hM ⊢
  intro i j
  obtain ⟨k, hk, hpos⟩ := hM (e.symm i) (e.symm j)
  refine ⟨k, hk, ?_⟩
  have : (Matrix.reindex e e M) ^ k = Matrix.reindex e e (M ^ k) :=
    (map_pow (Matrix.reindexAlgEquiv ℕ ℕ e) M k).symm
  rw [this]
  simpa using hpos

/-- The Perron root does not depend on the labelling of the indices. -/
lemma perronRoot_reindex (e : ι ≃ κ) {M : Matrix ι ι ℕ}
    (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot (Matrix.reindex e e M) (isIrreducible_reindex e hM) = perronRoot M hM := by
  obtain ⟨v, -, -, hv, -, hMv, -⟩ := perronRoot_spec M hM
  symm
  refine perronRoot_unique _ _ (fun k => v (e.symm k)) _ (fun k => (hv _).le) ?_ ?_
  · intro h
    have := congrFun h (e (Classical.arbitrary ι))
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at this
    exact (hv _).ne' this
  · ext k
    have h1 := congrFun hMv (e.symm k)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply] at h1 ⊢
    rw [← h1]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

end Reindex

/-- **Finitely many Perron roots below `K`, uniformly in the size.** For each `m ≥ 1` and `K`,
the Perron roots `≤ K` of irreducible `ℕ`-matrices on index types of cardinality `m` form a finite
set. (In Bestvina–Handel, the index type is the edge set of a graph with at most `3n - 3` edges.) -/
theorem finite_perronRoots_card (m : ℕ) (hm : 1 ≤ m) (K : ℝ) :
    {r : ℝ | ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ)
      (M : Matrix κ κ ℕ) (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible),
      Fintype.card κ = m ∧ perronRoot M hM = r ∧ r ≤ K}.Finite := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine (finite_perronRoots (ι := Fin m) K).subset ?_
  rintro r ⟨κ, _, _, _, M, hM, hcard, rfl, hK⟩
  let e : κ ≃ Fin m := Fintype.equivFinOfCardEq hcard
  exact ⟨Matrix.reindex e e M, isIrreducible_reindex e hM, perronRoot_reindex e hM, hK⟩
