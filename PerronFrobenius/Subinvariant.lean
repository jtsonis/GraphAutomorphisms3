import PerronFrobenius.Irreducible

/-!
# Subinvariant vectors (Collatz–Wielandt)

A nonnegative, nonzero vector `x` with `μ x ≤ A x` entrywise bounds the Perron root of an
irreducible nonnegative integer matrix `A` from below: `μ ≤ perronRoot A`
(`le_perronRoot_of_le_mulVec`).
-/

open Matrix

/-- **Collatz–Wielandt bound.**  A nonnegative, nonzero, subinvariant vector (`μ x ≤ A x`) bounds
the Perron root from below. -/
lemma le_perronRoot_of_le_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℕ) (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (x : ι → ℝ) (μ : ℝ) (hx : ∀ i, 0 ≤ x i) (i₀ : ι) (hi₀ : 0 < x i₀)
    (h : ∀ i, μ * x i ≤ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ x) i) :
    μ ≤ perronRoot A hA := by
  obtain ⟨-, w, -, -, hw, -, hAw, -⟩ := perronRoot_spec A hA
  have key := dotProduct_mulVec_transpose (A.map (Nat.cast : ℕ → ℝ)) w x
  rw [hAw, smul_dotProduct, smul_eq_mul] at key
  have hs : 0 < w ⬝ᵥ x :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hx i))
      ⟨i₀, Finset.mem_univ _, mul_pos (hw i₀) hi₀⟩
  have hle : μ * (w ⬝ᵥ x) ≤ w ⬝ᵥ ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ x) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc μ * (w i * x i) = w i * (μ * x i) := by ring
      _ ≤ w i * ((A.map (Nat.cast : ℕ → ℝ)) *ᵥ x) i := mul_le_mul_of_nonneg_left (h i) (hw i).le
  rw [key] at hle
  exact le_of_mul_le_mul_right hle hs
