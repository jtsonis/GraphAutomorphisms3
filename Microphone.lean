import PerronFrobenius
import HamSongLemma
import Irreducible
import TrainTrack
import TrainTrackTransition
import RootsAndPolynomials

open Matrix TrainTrack

/-!
# Microphone Theorem (Lean 4): problem statement

**Status: statement only.** Every proof in this file that is not a definition is `sorry`.
Nothing here is proved yet, and the theorems below are conjectures backed by computer search
(36 of 36 graphs with `n = a + b ≤ 12` agree; see `barbell_data.txt`).

## The graph

A graph is a *microphone* if its edges are `0-0` loops and `0-1` edges, with at least two `0-1`
edges. With `a` loops and `b ≥ 2` edges `0-1` it is `microphone a b`, the website's edge list
`0-0 ⋯ 0-0 0-1 ⋯ 0-1` (loops first). Its fundamental group is free of rank `a + b - 1`.
`0-0 0-1` (`b = 1`) is not a microphone, and `IsValidMicrophoneTransition` fails for it.

`a = 0` gives the `b`-onion, settled in `OnionTheorem.lean`; the theorems here assume `1 ≤ a`.

## The conjectured minimum

Let `ρ(p)` be the positive root of `p` (each polynomial below has exactly one, by Descartes' rule
of signs). For `1 ≤ a` and `2 ≤ b` the minimum stretch factor of an irreducible train track map of
`microphone a b` is conjectured to be

* `b = 2`: `ρ(x^(a+1) - x - 1)`                                     (the rose polynomial),
* `b = 3`: `min ρ(x^(a+3) - x^a - x - 1) ρ(x^(a+2) - 2x - 1)`        (chain and onion polynomials;
  the onion one wins from `a = 4` on),
* `b ≥ 4`: `ρ(x^(a+b) - x^a - x - 1)`                               (the chain polynomial).

## Main statements (all `sorry`)

* `Microphone.microphone_isValid_of_irreducibleTrainTrack` : transition matrices of irreducible
  train track maps are valid (`IsValidMicrophoneTransition`)
* `Microphone.microphone_minimal_perron_root` : no valid matrix has Perron root below the
  conjectured minimum. This matrix-level bound is *stronger* than the train track statement and
  might fail even if the train track statement holds; if so, `IsValidMicrophoneTransition` needs
  more fields.
* `Microphone.microphone_min_stretchFactor` : **the problem statement** — the conjectured minimum
  is attained by a train track map and no irreducible train track map does better.
-/

namespace Microphone

/-! ## The microphone graph -/

/-- `microphone a b`: vertices `false` (= 0) and `true` (= 1); `a` loops `inl i` at `0` and `b`
edges `inr j` from `0` to `1`. -/
abbrev microphone (a b : ℕ) : Graph where
  V := Bool
  E := Fin a ⊕ Fin b
  src _ := false
  tgt e := e.isRight

/-- The edges `0-1` (the stem). -/
def IsStem {a b : ℕ} (e : (microphone a b).E) : Prop := e.isRight

instance {a b : ℕ} (e : (microphone a b).E) : Decidable (IsStem e) := by
  unfold IsStem; infer_instance

/-- How many times row `i` of `M` crosses the stem: the number of `0-1` letters in `f(eᵢ)`. -/
def stemCount {a b : ℕ} (M : Matrix (microphone a b).E (microphone a b).E ℕ)
    (i : (microphone a b).E) : ℕ :=
  ∑ j : Fin b, M i (Sum.inr j)

/-! ## Valid transition matrices -/

instance {a b : ℕ} [NeZero b] : Nonempty (microphone a b).E := ⟨Sum.inr 0⟩

/-- Conditions satisfied by the transition matrix `M` of every irreducible expanding train track
map of `microphone a b` (`microphone_isValid_of_irreducibleTrainTrack`). Row convention:
`M i j` is the number of times `f(eᵢ)` crosses `eⱼ`.

* `two_le_b`: the graph is a microphone (at least two `0-1` edges), so `0-0 0-1` fails.
* `irreducible`, `expanding`: as for the rose and the onion.
* `abelianization`: there is an integer matrix `A` (the induced chain map) with `|A i j| ≤ M i j`
  and `M i j ≡ A i j (mod 2)` that maps the cycle space bijectively to itself (a homotopy
  equivalence induces an automorphism of `H₁`). Unlike the onion, the determinant of `A` itself
  need not be `±1`: optimal maps may send both vertices to `0` (the website's `phi=0,0`).
* `loop_even`: a loop goes to a closed path, which crosses the stem an even number of times.
* `stem_parity`: every `0-1` edge goes to a path from `f(0)` to `f(1)`, so all stem rows cross the
  stem with the same parity.

No `reduced` field (unlike the onion): a reduced path can cross the same `0-1` edge `e` several
times in a row of stem letters, e.g. `ē ℓ e f̄ ℓ e` with `ℓ` a loop, so the onion's bound
`2 * M i j ≤ outDeg + 1` has no direct analogue here. If the lower bound needs reducedness, the
right matrix-level condition still has to be found. -/
structure IsValidMicrophoneTransition (a b : ℕ) [NeZero b]
    (M : Matrix (microphone a b).E (microphone a b).E ℕ) : Prop where
  two_le_b : 2 ≤ b
  irreducible : (M.map (Nat.cast : ℕ → ℝ)).IsIrreducible
  expanding : 1 < perronRoot M irreducible
  abelianization :
    ∃ A : Matrix (microphone a b).E (microphone a b).E ℤ,
      Set.BijOn (fun c => Matrix.vecMul c A) (microphone a b).cycles (microphone a b).cycles ∧
      ∀ i j, |A i j| ≤ (M i j : ℤ) ∧ Even ((M i j : ℤ) - |A i j|)
  loop_even : ∀ i : Fin a, Even (stemCount M (Sum.inl i))
  stem_parity : ∀ i j : Fin b, stemCount M (Sum.inr i) % 2 = stemCount M (Sum.inr j) % 2

/-! ## The conjectured minimum -/

/-- The positive root of `p` (for the polynomials below there is exactly one). -/
noncomputable def posRoot (p : ℝ → ℝ) : ℝ := sInf {x : ℝ | 0 < x ∧ p x = 0}

/-- The chain polynomial `x^(a+b) - x^a - x - 1`. -/
def chainPoly (a b : ℕ) (x : ℝ) : ℝ := x ^ (a + b) - x ^ a - x - 1

/-- The rose polynomial `x^(a+1) - x - 1`. -/
def rosePoly (a : ℕ) (x : ℝ) : ℝ := x ^ (a + 1) - x - 1

/-- The onion polynomial `x^(a+2) - 2x - 1`. -/
def onionPoly (a : ℕ) (x : ℝ) : ℝ := x ^ (a + 2) - 2 * x - 1

/-- The conjectured minimum stretch factor of `microphone a b`. -/
noncomputable def microphoneStretch (a b : ℕ) : ℝ :=
  if b = 2 then posRoot (rosePoly a)
  else if b = 3 then min (posRoot (chainPoly a 3)) (posRoot (onionPoly a))
  else posRoot (chainPoly a b)

/-! ## Statements -/

/-- Transition matrices of irreducible expanding train track maps are valid. -/
theorem microphone_isValid_of_irreducibleTrainTrack {a b : ℕ} [NeZero b] (hb : 2 ≤ b)
    (f : GraphMap (microphone a b)) (hf : f.IsIrreducibleTrainTrack) :
    IsValidMicrophoneTransition a b f.transitionMatrix := by
  sorry

/-- No valid matrix on `microphone a b` has Perron root below the conjectured minimum. -/
theorem microphone_minimal_perron_root {a b : ℕ} [NeZero b] (ha : 1 ≤ a)
    {M : Matrix (microphone a b).E (microphone a b).E ℕ} (hM : IsValidMicrophoneTransition a b M) :
    microphoneStretch a b ≤ perronRoot M hM.irreducible := by
  sorry

/-- **The Microphone theorem (problem statement).** For `1 ≤ a` and `2 ≤ b`, some irreducible
train track map of `microphone a b` has stretch factor `microphoneStretch a b`, and no irreducible
train track map of `microphone a b` has a smaller one. -/
theorem microphone_min_stretchFactor {a b : ℕ} [NeZero b] (ha : 1 ≤ a) (hb : 2 ≤ b) :
    (∃ (f : GraphMap (microphone a b)) (hf : f.IsIrreducibleTrainTrack),
        f.stretchFactor hf = microphoneStretch a b) ∧
      ∀ (g : GraphMap (microphone a b)) (hg : g.IsIrreducibleTrainTrack),
        microphoneStretch a b ≤ g.stretchFactor hg := by
  sorry

end Microphone
