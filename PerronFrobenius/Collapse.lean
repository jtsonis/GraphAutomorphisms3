import PerronFrobenius.Irreducible

open Matrix

/-!
# Equal weights and collapsing an index

Two facts about left eigenvectors of `ℕ`-matrices, used for valence-two vertices of train track
maps (`BestvinaHandel/ValenceTwoWeights.lean`).

## Main definitions

* `collapseMatrix A a b`: drop the column `b` and add the row `b` to the row `a`

## Main results

* `left_eigen_pow`: `w A = ρ w` gives `w Aᵏ = ρᵏ w`
* `left_eigen_eq_of_bounded_diff`: if the columns `a`, `b` of every power `Aᵏ` differ by a bounded
  amount, every left eigenvector for an eigenvalue `ρ > 1` has `w a = w b`
* `collapseMatrix_left_eigen`: such a `w`, restricted, is a left eigenvector of the collapse
* `perronRoot_collapseMatrix`: an irreducible collapse keeps the Perron root
-/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A left eigenvector propagates to powers: `w Aᵏ = ρᵏ w`. -/
lemma left_eigen_pow (A : Matrix ι ι ℕ) {w : ι → ℝ} {ρ : ℝ}
    (hw : ∀ j, ∑ i, w i * A i j = ρ * w j) (k : ℕ) (j : ι) :
    ∑ i, w i * ((A ^ k) i j : ℝ) = ρ ^ k * w j := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ih, mul_assoc, ← Finset.mul_sum, hw]

/-- **Balanced columns have equal weights.** If the columns `a` and `b` of every power `Aᵏ` differ
by at most `C` in every row, then every left eigenvector `w A = ρ w` with `ρ > 1` gives `a` and `b`
the same weight: `ρᵏ |w a - w b|` stays bounded. -/
theorem left_eigen_eq_of_bounded_diff (A : Matrix ι ι ℕ) {w : ι → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hw : ∀ j, ∑ i, w i * A i j = ρ * w j) {a b : ι} (C : ℕ)
    (hC : ∀ k i, (A ^ k) i a ≤ (A ^ k) i b + C ∧ (A ^ k) i b ≤ (A ^ k) i a + C) :
    w a = w b := by
  set W := ∑ i, |w i|
  have hbound : ∀ k, ρ ^ k * |w a - w b| ≤ C * W := by
    intro k
    have hρk : 0 ≤ ρ ^ k := pow_nonneg (by linarith) k
    rw [← abs_of_nonneg hρk, ← abs_mul, mul_sub, ← left_eigen_pow A hw, ← left_eigen_pow A hw,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, mul_comm (C : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    obtain ⟨h1, h2⟩ := hC k i
    have h1' : ((A ^ k) i a : ℝ) ≤ (A ^ k) i b + C := by exact_mod_cast h1
    have h2' : ((A ^ k) i b : ℝ) ≤ (A ^ k) i a + C := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  by_contra hne
  have hδ : 0 < |w a - w b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * W / |w a - w b|) hρ
  rw [div_lt_iff₀ hδ] at hk
  linarith [hbound k]

/-- **Collapsing an index.** Drop the column `b` and add the row `b` to the row `a`: the transition
matrix of the map obtained by collapsing the edge `b` into the edge `a` before tightening
(Bestvina–Handel, Lemma 1.13). -/
def collapseMatrix (A : Matrix ι ι ℕ) (a b : ι) : Matrix {i // i ≠ b} {i // i ≠ b} ℕ :=
  fun x y => A x y + if x.1 = a then A b y else 0

/-- If `w` is a left eigenvector of `A` with `w a = w b`, its restriction is a left eigenvector of
the collapsed matrix, for the same eigenvalue. -/
theorem collapseMatrix_left_eigen (A : Matrix ι ι ℕ) {a b : ι} (hab : a ≠ b) {w : ι → ℝ}
    {ρ : ℝ} (hw : ∀ j, ∑ i, w i * A i j = ρ * w j) (heq : w a = w b) (y : {i // i ≠ b}) :
    ∑ x : {i // i ≠ b}, w x * collapseMatrix A a b x y = ρ * w y := by
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun i => w i * (A i y : ℝ)) b
  simp only [collapseMatrix, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, mul_add,
    Finset.sum_add_distrib]
  rw [← hw y, hsplit, add_comm]
  congr 1
  rw [Finset.sum_eq_single (⟨a, hab⟩ : {i // i ≠ b})]
  · simp [heq]
  · intro x _ hx
    have : x.1 ≠ a := fun h => hx (Subtype.ext h)
    simp [this]
  · simp

/-- With a positive left eigenvector and equal weights at `a` and `b`, an irreducible collapse
keeps the Perron root. -/
theorem perronRoot_collapseMatrix [Nonempty ι] {A : Matrix ι ι ℕ}
    (hA : (A.map (Nat.cast : ℕ → ℝ)).IsIrreducible) {a b : ι} (hab : a ≠ b)
    {w : ι → ℝ} (hwpos : ∀ i, 0 < w i)
    (hw : ∀ j, ∑ i, w i * A i j = perronRoot A hA * w j) (heq : w a = w b)
    [Nonempty {i // i ≠ b}]
    (hC : ((collapseMatrix A a b).map (Nat.cast : ℕ → ℝ)).IsIrreducible) :
    perronRoot (collapseMatrix A a b) hC = perronRoot A hA := by
  refine perronRoot_eq_of_left_eigen _ hC (fun x => w x) _ (fun x => (hwpos x).le)
    (fun h0 => ?_) (collapseMatrix_left_eigen A hab hw heq)
  have := congrFun h0 ⟨a, hab⟩
  simp at this
  exact (hwpos a).ne' this
