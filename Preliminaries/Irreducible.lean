import Preliminaries.PerronFrobenius

open Matrix

/-!
# Irreducible `ℕ`-matrices

A transition matrix `A : Matrix ι ι ℕ` is called irreducible when its real cast
`A.map (Nat.cast : ℕ → ℝ)` is `Matrix.IsIrreducible`. This file collects the API used by
`HamSongLemma`, `TrainTrack` and `RoseTheorem` for such matrices.

## Main definitions

* `perronRoot`: the Perron root of an irreducible `ℕ`-matrix (the `r` chosen in
  `perron_frobenius_nat`)

## Main results

* `isIrreducible_nat_iff`: irreducibility of the real cast is the walk condition
  `∀ i j, ∃ k > 0, 0 < (A ^ k) i j` on the `ℕ`-matrix itself
* `isIrreducible_nat_iff_transGen`: irreducibility is strong connectivity of the digraph of `A`
* `perronRoot_spec`, `perronRoot_unique`, `perronRoot_congr`
* `perronRoot_mono`: `M₁ ≤ M₂` entrywise implies `perronRoot M₁ ≤ perronRoot M₂`
* `perronRoot_le_of_left_subeigen`, `perronRoot_lt_of_left_subeigen`: a nonnegative left
  sub-eigenvector `u A ≤ μ u` bounds the Perron root (strictly, if strict somewhere)
* `one_le_perronRoot`, `rowSum_eq_one_of_perronRoot_le_one`: Perron root `1` forces a permutation
  matrix
* `perronRoot_le_of_le_submatrix`, `perronRoot_lt_of_le_submatrix`: a matrix bounded by a principal
  submatrix of an irreducible `M` has a smaller Perron root, strictly unless it is that whole
  matrix (Bestvina–Handel, Remarks 1.6 and 1.12)
* `perronRoot_eq_of_left_eigen`: a nonnegative nonzero left eigenvector computes the Perron root
* `isIrreducible_lumpMatrix`, `perronRoot_lumpMatrix`: lumping rows that are constant along the
  fibres of a map preserves irreducibility and the Perron root (Bestvina–Handel, Lemma 1.15)
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Casting `ℕ`-matrices to `ℝ` -/

lemma map_cast_nonneg (A : Matrix ι ι ℕ) : ∀ i j, 0 ≤ (A.map (Nat.cast : ℕ → ℝ)) i j :=
  fun i j => by rw [Matrix.map_apply]; exact Nat.cast_nonneg _

lemma map_cast_pow (A : Matrix ι ι ℕ) (k : ℕ) :
    (A.map (Nat.cast : ℕ → ℝ)) ^ k = (A ^ k).map (Nat.cast : ℕ → ℝ) := by
  have := map_pow (Nat.castRingHom ℝ).mapMatrix A k
  simpa [RingHom.mapMatrix_apply] using this.symm

/-- Concatenating a walk of length `a` from `p` to `r` with a walk of length `b` from `r`
to `q`. -/
lemma pos_pow_add (A : Matrix ι ι ℕ)
    {p r q : ι} {a b : ℕ} (h1 : 0 < (A ^ a) p r) (h2 : 0 < (A ^ b) r q) :
    0 < (A ^ (a + b)) p q := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos' (fun l _ => Nat.zero_le _) ⟨r, Finset.mem_univ r, Nat.mul_pos h1 h2⟩

/-! ## Irreducibility -/

/-- Irreducibility of the real cast of an `ℕ`-matrix, stated on the `ℕ`-matrix. -/
lemma isIrreducible_nat_iff (A : Matrix ι ι ℕ) :
    (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible ↔ ∀ i j, ∃ k > 0, 0 < (A ^ k) i j := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (map_cast_nonneg A)]
  simp only [map_cast_pow, Matrix.map_apply, Nat.cast_pos]

/-- Irreducibility is strong connectivity of the digraph with an arrow `i → j` when `0 < A i j`. -/
lemma isIrreducible_nat_iff_transGen (A : Matrix ι ι ℕ) :
    (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible ↔
      ∀ i j, Relation.TransGen (fun a b => 0 < A a b) i j := by
  rw [isIrreducible_nat_iff]
  constructor
  · intro h i j
    obtain ⟨k, hk, hpos⟩ := h i j
    induction k, (hk : 1 ≤ k) using Nat.le_induction generalizing j with
    | base => exact Relation.TransGen.single (by simpa using hpos)
    | succ k hk ih =>
      rw [pow_succ, Matrix.mul_apply] at hpos
      obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      exact (ih r (Nat.pos_of_ne_zero (left_ne_zero_of_mul hr))).tail
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul hr))
  · intro h i j
    induction h i j with
    | single hab => exact ⟨1, one_pos, by simpa using hab⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk, hpos⟩ := ih
      exact ⟨k + 1, Nat.succ_pos k, pos_pow_add A hpos (by simpa using hbc)⟩

/-! ## The Perron root -/

section Perron

variable [Nonempty ι]

/-- Perron root of an `ℕ`-matrix whose real cast is irreducible
(the `r` chosen in `perron_frobenius_nat`). -/
noncomputable def perronRoot (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) : ℝ :=
  (perron_frobenius_nat A hA).choose

/-- The defining properties of `perronRoot` (the body of `HasPerronFrobenius`). -/
lemma perronRoot_spec (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    ∃ (v w : ι → ℝ), 0 < perronRoot A hA ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      (A.map (Nat.cast : ℕ → ℝ)) *ᵥ v = perronRoot A hA • v ∧
      (A.map (Nat.cast : ℕ → ℝ))ᵀ *ᵥ w = perronRoot A hA • w ∧
      (∀ (μ : ℂ) (z : ι → ℂ), z ≠ 0 →
        ((A.map (Nat.cast : ℕ → ℝ)).map (algebraMap ℝ ℂ)) *ᵥ z = μ • z →
          ‖μ‖ ≤ perronRoot A hA) ∧
      (∀ (x : ι → ℝ) (μ : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 →
        (A.map (Nat.cast : ℕ → ℝ)) *ᵥ x = μ • x → μ = perronRoot A hA) ∧
      (∀ u : ι → ℝ, (A.map (Nat.cast : ℕ → ℝ)) *ᵥ u = perronRoot A hA • u →
        ∃ c : ℝ, u = c • v) ∧
      (∀ (k : ℕ) (x : ι → ℝ),
        ((A.map (Nat.cast : ℕ → ℝ) - perronRoot A hA • (1 : Matrix ι ι ℝ)) ^ k) *ᵥ x = 0 →
          ∃ c : ℝ, x = c • v) :=
  (perron_frobenius_nat A hA).choose_spec

/-- Any nonnegative nonzero eigenvector has eigenvalue `perronRoot`. -/
lemma perronRoot_unique (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (x : ι → ℝ) (μ : ℝ) (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0)
    (h : (A.map (Nat.cast : ℕ → ℝ)) *ᵥ x = μ • x) :
    μ = perronRoot A hA := by
  obtain ⟨_, _, -, -, -, -, -, -, honly, -, -⟩ := perronRoot_spec A hA
  exact honly x μ hx hx0 h

/-- `perronRoot` only depends on the matrix (the irreducibility proof is irrelevant). -/
lemma perronRoot_congr {A B : Matrix ι ι ℕ} (h : A = B)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot A hA = perronRoot B (h ▸ hA) := by
  subst h; rfl

/-! ### Monotonicity -/

/-- For an `ℕ`-matrix, `perronRoot` is the Perron root `perronRootReal` of its real cast. -/
lemma perronRoot_eq_perronRootReal (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot A hA = perronRootReal (A.map (Nat.cast : ℕ → ℝ)) hA := rfl

/-- **Monotonicity of the Perron root, `ℕ`-matrices.** If `M₁ i j ≤ M₂ i j` for all `i, j`, and
both are irreducible, then `perronRoot M₁ ≤ perronRoot M₂`: a transition matrix with larger entries
has a larger stretch factor (from `perronRootReal_mono` in `PerronFrobenius.lean`). -/
theorem perronRoot_mono {M₁ M₂ : Matrix ι ι ℕ} (h₁ : (M₁.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (h₂ : (M₂.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (hle : ∀ i j, M₁ i j ≤ M₂ i j) :
    perronRoot M₁ h₁ ≤ perronRoot M₂ h₂ :=
  perronRootReal_mono h₁ h₂ fun i j => by
    simp only [Matrix.map_apply]
    exact_mod_cast hle i j

/-! ### Comparison with sub-eigenvectors -/

/-- A nonnegative nonzero *left* sub-eigenvector bounds the Perron root: if `u A ≤ μ u` then
`perronRoot A ≤ μ`. -/
theorem perronRoot_le_of_left_subeigen (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (u : ι → ℝ) (μ : ℝ) (hu : ∀ i, 0 ≤ u i)
    (hu0 : u ≠ 0) (h : ∀ j, ∑ i, u i * A i j ≤ μ * u j) : perronRoot A hA ≤ μ := by
  obtain ⟨v, -, -, hv, -, hAv, -⟩ := perronRoot_spec A hA
  have huv : 0 < ∑ j, u j * v j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hu i) (hv i).le)
      ⟨j, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hu j) (Ne.symm hj)) (hv j)⟩
  have key : ∑ j, (∑ i, u i * A i j) * v j = perronRoot A hA * ∑ j, u j * v j := by
    have hrow : ∀ i, ∑ j, (A i j : ℝ) * v j = perronRoot A hA * v i := fun i => by
      simpa [Matrix.mulVec, dotProduct] using congrFun hAv i
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hle : ∑ j, (∑ i, u i * A i j) * v j ≤ ∑ j, (μ * u j) * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (hv j).le
  rw [key] at hle
  simp_rw [mul_assoc, ← Finset.mul_sum] at hle
  exact le_of_mul_le_mul_right hle huv

/-- The strict version: if moreover `(u A) j < μ u j` for some `j`, then `perronRoot A < μ`. -/
theorem perronRoot_lt_of_left_subeigen (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (u : ι → ℝ) (μ : ℝ) (hu : ∀ i, 0 ≤ u i)
    (hu0 : u ≠ 0) (h : ∀ j, ∑ i, u i * A i j ≤ μ * u j)
    (hlt : ∃ j, ∑ i, u i * A i j < μ * u j) : perronRoot A hA < μ := by
  obtain ⟨v, -, -, hv, -, hAv, -⟩ := perronRoot_spec A hA
  have huv : 0 < ∑ j, u j * v j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hu i) (hv i).le)
      ⟨j, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hu j) (Ne.symm hj)) (hv j)⟩
  have key : ∑ j, (∑ i, u i * A i j) * v j = perronRoot A hA * ∑ j, u j * v j := by
    have hrow : ∀ i, ∑ j, (A i j : ℝ) * v j = perronRoot A hA * v i := fun i => by
      simpa [Matrix.mulVec, dotProduct] using congrFun hAv i
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨j₀, hj₀⟩ := hlt
  have hlt' : ∑ j, (∑ i, u i * A i j) * v j < ∑ j, (μ * u j) * v j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (h j) (hv j).le)
      ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_right hj₀ (hv j₀)⟩
  rw [key] at hlt'
  simp_rw [mul_assoc, ← Finset.mul_sum] at hlt'
  exact lt_of_mul_lt_mul_right hlt' huv.le

/-- The Perron root of an irreducible `ℕ`-matrix is at least `1`. -/
theorem one_le_perronRoot (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    1 ≤ perronRoot A hA := by
  obtain ⟨v, -, -, hv, -, hAv, -⟩ := perronRoot_spec A hA
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  obtain ⟨j, hij⟩ : ∃ j, 0 < A i j := by
    have := (isIrreducible_nat_iff_transGen A).mp hA i i
    obtain ⟨j, hj, -⟩ := Relation.TransGen.head'_iff.mp this
    exact ⟨j, hj⟩
  have hrow : ∑ j, (A i j : ℝ) * v j = perronRoot A hA * v i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hAv i
  have : v i ≤ ∑ j, (A i j : ℝ) * v j :=
    calc v i ≤ (A i j : ℝ) * v j := by
          have h1 : (1 : ℝ) ≤ A i j := by exact_mod_cast hij
          nlinarith [hi j (Finset.mem_univ _), hv i]
      _ ≤ _ := Finset.single_le_sum (f := fun j => (A i j : ℝ) * v j)
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hv k).le) (Finset.mem_univ j)
  rw [hrow] at this
  nlinarith [hv i]

/-- If the Perron root is `1`, every row of the matrix has sum `1` (the matrix is a permutation
matrix). -/
theorem rowSum_eq_one_of_perronRoot_le_one (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (h1 : perronRoot A hA ≤ 1) (i : ι) :
    ∑ j, A i j = 1 := by
  obtain ⟨v, -, -, hv, -, hAv, -⟩ := perronRoot_spec A hA
  have hrow : ∀ i, ∑ j, (A i j : ℝ) * v j = perronRoot A hA * v i := fun i => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hAv i
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  set m := v i₀
  -- the set where `v` is minimal is closed under arrows, and on it the row sums are `1`
  have hclosed : ∀ i, v i = m → (∑ j, A i j = 1) ∧ ∀ j, 0 < A i j → v j = m := by
    intro i hi
    have hle : ∑ j, (A i j : ℝ) * v j ≤ m := by
      rw [hrow, hi]; nlinarith [hv i₀]
    have hge : ∀ j, (A i j : ℝ) * m ≤ (A i j : ℝ) * v j := fun j =>
      mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ _)) (Nat.cast_nonneg _)
    have hsum : (∑ j, (A i j : ℝ)) * m ≤ m := by
      rw [Finset.sum_mul]; exact (Finset.sum_le_sum fun j _ => hge j).trans hle
    have hpos : 0 < ∑ j, A i j := by
      have := (isIrreducible_nat_iff_transGen A).mp hA i i
      obtain ⟨j, hj, -⟩ := Relation.TransGen.head'_iff.mp this
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ _, hj⟩
    have hs1 : ∑ j, A i j = 1 := by
      have : ((∑ j, A i j : ℕ) : ℝ) ≤ 1 := by
        push_cast
        exact le_of_mul_le_mul_right (by simpa using hsum) (hv i₀)
      have : ∑ j, A i j ≤ 1 := by exact_mod_cast this
      omega
    refine ⟨hs1, fun j hj => ?_⟩
    by_contra hne
    have hlt : m < v j := lt_of_le_of_ne (hi₀ j (Finset.mem_univ _)) (Ne.symm hne)
    have : (A i j : ℝ) * m < (A i j : ℝ) * v j :=
      mul_lt_mul_of_pos_left hlt (by exact_mod_cast hj)
    have hstrict : (∑ j, (A i j : ℝ)) * m < ∑ j, (A i j : ℝ) * v j := by
      rw [Finset.sum_mul]
      exact Finset.sum_lt_sum (fun k _ => hge k) ⟨j, Finset.mem_univ _, this⟩
    have : ((∑ j, A i j : ℕ) : ℝ) = 1 := by exact_mod_cast hs1
    push_cast at this
    rw [this, one_mul] at hstrict
    linarith
  -- every vertex is reachable from `i₀`
  have hreach : ∀ i, Relation.ReflTransGen (fun a b => 0 < A a b) i₀ i → v i = m := by
    intro i h
    induction h with
    | refl => rfl
    | tail _ hab ih => exact (hclosed _ ih).2 _ hab
  exact (hclosed i (hreach i ((isIrreducible_nat_iff_transGen A).mp hA i₀ i).to_reflTransGen)).1

end Perron

/-! ### Comparison with submatrices -/

/-- A chain from outside `P` into `P` has an arrow from outside `P` into `P`. -/
lemma exists_arrow_into {α : Type*} {R : α → α → Prop} {P : α → Prop} {a b : α}
    (h : Relation.TransGen R a b) (ha : ¬ P a) (hb : P b) : ∃ i j, ¬ P i ∧ R i j ∧ P j := by
  induction h with
  | single hab => exact ⟨a, _, ha, hab, hb⟩
  | @tail c d _ hcd ih =>
    by_cases hc : P c
    · exact ih hc
    · exact ⟨c, d, hc, hcd, hb⟩

section Submatrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Nonempty ι]

/-- **Bestvina–Handel, Remarks 1.6 and 1.12.** Let `M` be irreducible and let `N`, indexed by `κ`,
be bounded entrywise by the principal submatrix of `M` on an injection `g : κ → ι`. Then
`perronRoot N ≤ perronRoot M`. -/
theorem perronRoot_le_of_le_submatrix {M : Matrix ι ι ℕ} {N : Matrix κ κ ℕ}
    (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (hN : (N.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (g : κ → ι) (hg : Function.Injective g) (hle : ∀ a b, N a b ≤ M (g a) (g b)) :
    perronRoot N hN ≤ perronRoot M hM := by
  obtain ⟨-, w, -, -, hw, -, hMw, -⟩ := perronRoot_spec M hM
  have hcol : ∀ j, ∑ i, w i * M i j = perronRoot M hM * w j := fun j => by
    have := congrFun hMw j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine perronRoot_le_of_left_subeigen N hN (w ∘ g) _ (fun a => (hw _).le)
    (fun h => (hw (g (Classical.arbitrary κ))).ne' (congrFun h _)) fun b => ?_
  calc ∑ a, (w ∘ g) a * N a b ≤ ∑ a, w (g a) * M (g a) (g b) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hle a b)
          (hw _).le
    _ = ∑ i ∈ Finset.univ.map ⟨g, hg⟩, w i * M i (g b) := by simp
    _ ≤ ∑ i, w i * M i (g b) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
    _ = perronRoot M hM * (w ∘ g) b := hcol _

/-- The strict version: if `N` differs from the principal submatrix (some entry is smaller, or
`g` misses an index), then `perronRoot N < perronRoot M`. -/
theorem perronRoot_lt_of_le_submatrix {M : Matrix ι ι ℕ} {N : Matrix κ κ ℕ}
    (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (hN : (N.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (g : κ → ι) (hg : Function.Injective g) (hle : ∀ a b, N a b ≤ M (g a) (g b))
    (hne : (∃ a b, N a b < M (g a) (g b)) ∨ ¬ Function.Surjective g) :
    perronRoot N hN < perronRoot M hM := by
  obtain ⟨-, w, -, -, hw, -, hMw, -⟩ := perronRoot_spec M hM
  have hcol : ∀ j, ∑ i, w i * M i j = perronRoot M hM * w j := fun j => by
    have := congrFun hMw j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have step1 : ∀ b, ∑ a, (w ∘ g) a * N a b ≤ ∑ a, w (g a) * M (g a) (g b) := fun b =>
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hle a b) (hw _).le
  have step2 : ∀ b, ∑ a, w (g a) * M (g a) (g b) =
      ∑ i ∈ Finset.univ.map ⟨g, hg⟩, w i * M i (g b) := fun b => by simp
  have step3 : ∀ b, ∑ i ∈ Finset.univ.map ⟨g, hg⟩, w i * M i (g b) ≤ ∑ i, w i * M i (g b) :=
    fun b => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => mul_nonneg (hw i).le (Nat.cast_nonneg _)
  refine perronRoot_lt_of_left_subeigen N hN (w ∘ g) _ (fun a => (hw _).le)
    (fun h => (hw (g (Classical.arbitrary κ))).ne' (congrFun h _))
    (fun b => (step1 b).trans ((step2 b).trans_le (step3 b)) |>.trans_eq (hcol _)) ?_
  rcases hne with ⟨a, b, hab⟩ | hns
  · refine ⟨b, ?_⟩
    have : ∑ a, (w ∘ g) a * N a b < ∑ a, w (g a) * M (g a) (g b) :=
      Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hle a b)
        (hw _).le) ⟨a, Finset.mem_univ _,
          mul_lt_mul_of_pos_left (by exact_mod_cast hab) (hw _)⟩
    exact (this.trans_le ((step2 b).trans_le (step3 b))).trans_eq (hcol _)
  · -- an arrow from outside the image of `g` into it
    rw [Function.Surjective] at hns
    push Not at hns
    obtain ⟨i₀, hi₀⟩ := hns
    obtain ⟨i, j, hi, hij, b, rfl⟩ := exists_arrow_into
      ((isIrreducible_nat_iff_transGen M).mp hM i₀ (g (Classical.arbitrary κ)))
      (P := fun j => ∃ b, g b = j) (fun ⟨a, ha⟩ => hi₀ a ha) ⟨_, rfl⟩
    refine ⟨b, ?_⟩
    have hi' : i ∉ Finset.univ.map ⟨g, hg⟩ := by simpa using fun a h => hi ⟨a, h⟩
    have : ∑ k ∈ Finset.univ.map ⟨g, hg⟩, w k * M k (g b) < ∑ k, w k * M k (g b) :=
      Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ i) hi'
        (mul_pos (hw i) (by exact_mod_cast hij)) fun k _ _ => mul_nonneg (hw k).le (Nat.cast_nonneg _)
    exact ((step1 b).trans_lt ((step2 b).trans_lt this)).trans_eq (hcol _)

end Submatrix

/-! ### Lumping equal rows -/

section Lump

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The lumped matrix: rows are read off at a section `σ` of `π : ι → κ`, and columns in a fibre
of `π` are added up. When the rows of `M` are constant along the fibres of `π`, this is the
matrix of `M` acting on the quotient (Bestvina–Handel, the matrix `M₁` in Lemma 1.15). -/
def lumpMatrix (M : Matrix ι ι ℕ) (π : ι → κ) (σ : κ → ι) : Matrix κ κ ℕ :=
  fun x y => ∑ z ∈ Finset.univ.filter (fun z => π z = y), M (σ x) z

omit [DecidableEq ι] [Fintype κ] in
lemma le_lumpMatrix (M : Matrix ι ι ℕ) (π : ι → κ) (σ : κ → ι) (hrow : ∀ i, M i = M (σ (π i)))
    (i z : ι) : M i z ≤ lumpMatrix M π σ (π i) (π z) := by
  rw [hrow i]
  exact Finset.single_le_sum (f := fun z => M (σ (π i)) z) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- Lumping rows that are constant along the fibres preserves irreducibility. -/
theorem isIrreducible_lumpMatrix {M : Matrix ι ι ℕ} (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (π : ι → κ) (σ : κ → ι) (hσ : ∀ x, π (σ x) = x) (hrow : ∀ i, M i = M (σ (π i))) :
    ((lumpMatrix M π σ).map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  rw [isIrreducible_nat_iff_transGen] at hM ⊢
  intro x y
  have := Relation.TransGen.lift (p := fun a b => 0 < lumpMatrix M π σ a b) π
    (fun a b hab => lt_of_lt_of_le hab (le_lumpMatrix M π σ hrow a b)) _ _ (hM (σ x) (σ y))
  simpa [Function.onFun, hσ] using this

/-- A nonnegative nonzero left eigenvector computes the Perron root. -/
theorem perronRoot_eq_of_left_eigen [Nonempty ι] (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (u : ι → ℝ) (μ : ℝ) (hu : ∀ i, 0 ≤ u i)
    (hu0 : u ≠ 0) (h : ∀ j, ∑ i, u i * A i j = μ * u j) : perronRoot A hA = μ := by
  obtain ⟨v, -, -, hv, -, hAv, -⟩ := perronRoot_spec A hA
  have huv : 0 < ∑ j, u j * v j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hu i) (hv i).le)
      ⟨j, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hu j) (Ne.symm hj)) (hv j)⟩
  have key : ∑ j, (∑ i, u i * A i j) * v j = perronRoot A hA * ∑ j, u j * v j := by
    have hrow : ∀ i, ∑ j, (A i j : ℝ) * v j = perronRoot A hA * v i := fun i => by
      simpa [Matrix.mulVec, dotProduct] using congrFun hAv i
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h, mul_assoc, ← Finset.mul_sum] at key
  exact (mul_right_cancel₀ huv.ne' key).symm

/-- Lumping rows that are constant along the fibres preserves the Perron root. -/
theorem perronRoot_lumpMatrix [Nonempty ι] [Nonempty κ] {M : Matrix ι ι ℕ}
    (hM : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (π : ι → κ) (σ : κ → ι)
    (hrow : ∀ i, M i = M (σ (π i)))
    (hN : ((lumpMatrix M π σ).map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot (lumpMatrix M π σ) hN = perronRoot M hM := by
  obtain ⟨-, w, -, -, hw, -, hMw, -⟩ := perronRoot_spec M hM
  have hcol : ∀ j, ∑ i, w i * M i j = perronRoot M hM * w j := fun j => by
    have := congrFun hMw j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  set v : κ → ℝ := fun y => ∑ i ∈ Finset.univ.filter (fun i => π i = y), w i with hv
  refine perronRoot_eq_of_left_eigen _ hN v _ (fun y => Finset.sum_nonneg fun i _ => (hw i).le)
    (fun h0 => ?_) fun y => ?_
  · obtain i : ι := Classical.arbitrary _
    have h1 := congrFun h0 (π i)
    have : 0 < v (π i) := Finset.sum_pos' (fun j _ => (hw j).le)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hw i⟩
    simp only [Pi.zero_apply] at h1
    linarith
  calc ∑ x, v x * (lumpMatrix M π σ x y : ℝ)
      = ∑ x, ∑ i ∈ Finset.univ.filter (fun i => π i = x),
          w i * ∑ z ∈ Finset.univ.filter (fun z => π z = y), (M i z : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2.symm, lumpMatrix, hrow i]
        push_cast
        rfl
    _ = ∑ i, w i * ∑ z ∈ Finset.univ.filter (fun z => π z = y), (M i z : ℝ) :=
        Finset.sum_fiberwise _ _ _
    _ = ∑ z ∈ Finset.univ.filter (fun z => π z = y), ∑ i, w i * (M i z : ℝ) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = perronRoot M hM * v y := by
        rw [hv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => hcol z

end Lump
