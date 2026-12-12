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

end Perron
