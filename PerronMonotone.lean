import Irreducible

open Matrix

/-!
# Monotonicity of the Perron root

**Theorem.** If `M₁` and `M₂` are Perron–Frobenius matrices (irreducible, nonnegative) with
`M₁ i j ≤ M₂ i j` for all `i, j`, then `ρ(M₁) ≤ ρ(M₂)`.

Here `ρ(M)` is the Perron root: the eigenvalue `r` of `perron_frobenius`, which has a positive
eigenvector and bounds the modulus of every complex eigenvalue (so it is the spectral radius).

**Proof.** Take a positive right eigenvector `M₁ v = ρ(M₁) v` and a positive left eigenvector
`M₂ᵀ w = ρ(M₂) w`. Then

    ρ(M₁) (w ⬝ v) = w ⬝ (M₁ v) ≤ w ⬝ (M₂ v) = (M₂ᵀ w) ⬝ v = ρ(M₂) (w ⬝ v),

using `v, w ≥ 0` and `M₁ ≤ M₂` for the middle step, and `w ⬝ v > 0`.

## Main definitions

* `perronRootReal A hA`: the Perron root of an irreducible real matrix

## Main results

* `eigenvalue_le_of_le`: the inequality for any right eigenpair of `M₁` and positive left eigenpair
  of `M₂`
* `perronRootReal_mono`: the theorem, for real matrices
* `perronRoot_mono`: the theorem, for `ℕ`-matrices (`perronRoot` of `Irreducible.lean`, the stretch
  factor of a transition matrix)
-/

variable {ι : Type*} [Fintype ι]

/-- If `M₁ ≤ M₂` entrywise, `M₁ v = r v` with `v ≥ 0`, `M₂ᵀ w = s w` with `w ≥ 0`, and
`w ⬝ v > 0`, then `r ≤ s`. -/
theorem eigenvalue_le_of_le {M₁ M₂ : Matrix ι ι ℝ} (hle : ∀ i j, M₁ i j ≤ M₂ i j)
    {r s : ℝ} {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hwv : 0 < w ⬝ᵥ v)
    (h₁ : M₁ *ᵥ v = r • v) (h₂ : M₂ᵀ *ᵥ w = s • w) : r ≤ s := by
  have hmid : w ⬝ᵥ (M₁ *ᵥ v) ≤ w ⬝ᵥ (M₂ *ᵥ v) := by
    unfold dotProduct
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
    unfold Matrix.mulVec dotProduct
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle i j) (hv j)
  have hl : w ⬝ᵥ (M₁ *ᵥ v) = r * (w ⬝ᵥ v) := by
    rw [h₁, dotProduct_smul, smul_eq_mul]
  have hr : w ⬝ᵥ (M₂ *ᵥ v) = s * (w ⬝ᵥ v) := by
    rw [dotProduct_mulVec_transpose, h₂, smul_dotProduct, smul_eq_mul]
  rw [hl, hr] at hmid
  exact le_of_mul_le_mul_right hmid hwv

section Real

variable [Nonempty ι] [DecidableEq ι]

/-- The Perron root of an irreducible (nonnegative) real matrix: the eigenvalue `r` of
`perron_frobenius`. -/
noncomputable def perronRootReal (A : Matrix ι ι ℝ) (hA : A.IsIrreducible) : ℝ :=
  (perron_frobenius hA).choose

lemma perronRootReal_spec (A : Matrix ι ι ℝ) (hA : A.IsIrreducible) :
    ∃ (v w : ι → ℝ), 0 < perronRootReal A hA ∧ (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      A *ᵥ v = perronRootReal A hA • v ∧ Aᵀ *ᵥ w = perronRootReal A hA • w ∧
      (∀ (μ : ℂ) (z : ι → ℂ), z ≠ 0 →
        (A.map (algebraMap ℝ ℂ)) *ᵥ z = μ • z → ‖μ‖ ≤ perronRootReal A hA) ∧
      (∀ (x : ι → ℝ) (μ : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 → A *ᵥ x = μ • x →
        μ = perronRootReal A hA) ∧
      (∀ u : ι → ℝ, A *ᵥ u = perronRootReal A hA • u → ∃ c : ℝ, u = c • v) ∧
      (∀ (k : ℕ) (x : ι → ℝ),
        ((A - perronRootReal A hA • (1 : Matrix ι ι ℝ)) ^ k) *ᵥ x = 0 → ∃ c : ℝ, x = c • v) :=
  (perron_frobenius hA).choose_spec

/-- **Monotonicity of the Perron root.** If `M₁, M₂` are irreducible nonnegative real matrices
with `M₁ i j ≤ M₂ i j` for all `i, j`, then `ρ(M₁) ≤ ρ(M₂)`. -/
theorem perronRootReal_mono {M₁ M₂ : Matrix ι ι ℝ} (h₁ : M₁.IsIrreducible)
    (h₂ : M₂.IsIrreducible) (hle : ∀ i j, M₁ i j ≤ M₂ i j) :
    perronRootReal M₁ h₁ ≤ perronRootReal M₂ h₂ := by
  obtain ⟨v, -, -, hv, -, hMv, -⟩ := perronRootReal_spec M₁ h₁
  obtain ⟨-, w, -, -, hw, -, hMw, -⟩ := perronRootReal_spec M₂ h₂
  have hwv : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty
  exact eigenvalue_le_of_le hle (fun i => (hv i).le) (fun i => (hw i).le) hwv hMv hMw

/-- For an `ℕ`-matrix, `perronRoot` (`Irreducible.lean`) is the Perron root of its real cast. -/
lemma perronRoot_eq_perronRootReal (A : Matrix ι ι ℕ)
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot A hA = perronRootReal (A.map (Nat.cast : ℕ → ℝ)) hA := rfl

/-- **Monotonicity of the Perron root, `ℕ`-matrices.** If `M₁ i j ≤ M₂ i j` for all `i, j`, and
both are irreducible, then `perronRoot M₁ ≤ perronRoot M₂`: a transition matrix with larger entries
has a larger stretch factor. -/
theorem perronRoot_mono {M₁ M₂ : Matrix ι ι ℕ} (h₁ : (M₁.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (h₂ : (M₂.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (hle : ∀ i j, M₁ i j ≤ M₂ i j) :
    perronRoot M₁ h₁ ≤ perronRoot M₂ h₂ :=
  perronRootReal_mono h₁ h₂ fun i j => by
    simp only [Matrix.map_apply]
    exact_mod_cast hle i j

end Real
