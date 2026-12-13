import «Proven Examples».Barbell1.Swap
import «Proven Examples».Barbell1.Identity
import «Proven Examples».Barbell1.Collapse

open Matrix TrainTrack

/-!
# The minimal stretch factor of `barbell1` (Lean 4)

`barbell1 n = barbellGraph n 1` is the website's `n(0-0) 0-1 n(1-1)`: `n` loops `Aᵢ` at `0`, `n` loops
`Bᵢ` at `1`, and one stem `S` from `0` to `1`. Its rank is `2n`.

`Barbell.barbell1_upper` (`Barbell.lean`) gives an irreducible train track map with stretch factor
`stretch1 n`, the root `> 1` of `x^(2n+1) - x^(2n) - x² - 1`. This file proves that no irreducible
train track map does better, by cases on the vertex map (`Barbell1/Swap.lean`,
`Barbell1/Identity.lean`, `Barbell1/Collapse.lean`).
-/

namespace Barbell

/-- **Lower bound.** Every irreducible train track map of `barbell1 n` (`n ≥ 2`) has stretch factor
at least `stretch1 n`. -/
theorem barbell1_lower {n : ℕ} (hn : 2 ≤ n) (f : GraphMap (barbellGraph n 1))
    (hf : f.IsIrreducibleTrainTrack) : stretch1 n ≤ f.stretchFactor hf := by
  by_cases hφ : f.vmap false = f.vmap true
  · exact barbell1_lower_collapse hn f hf hφ
  · cases h0 : f.vmap false <;> cases h1 : f.vmap true <;> rw [h0, h1] at hφ <;>
      simp only [not_true_eq_false] at hφ
    · exact barbell1_lower_id hn f hf h0 h1
    · exact barbell1_lower_swap hn f hf h0 h1

/-- **The barbell1 theorem (problem statement).** For `2 ≤ n`, some irreducible train track map of
`barbell1 n = n(0-0) 0-1 n(1-1)` has stretch factor `stretch1 n` (the root `> 1` of
`x^(2n+1) - x^(2n) - x² - 1`), and no irreducible train track map of `barbell1 n` has a smaller
one. -/
theorem barbell1_min_stretchFactor {n : ℕ} (hn : 2 ≤ n) :
    (∃ (f : GraphMap (barbellGraph n 1)) (hf : f.IsIrreducibleTrainTrack),
        f.stretchFactor hf = stretch1 n) ∧
      ∀ (g : GraphMap (barbellGraph n 1)) (hg : g.IsIrreducibleTrainTrack),
        stretch1 n ≤ g.stretchFactor hg :=
  ⟨barbell1_upper hn, fun g hg => barbell1_lower hn g hg⟩

end Barbell
