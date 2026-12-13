import «Proven Examples».Barbell2

open Matrix TrainTrack

/-!
# `barbell1`: the lower bound when the vertex map fixes both vertices

`barbell1 n = barbellGraph n 1`: `n` loops `Aᵢ` at `0` (= `false`), `n` loops `Bᵢ` at `1`
(= `true`), one stem `S` from `0` to `1`. `stretch1 n` is the root `> 1` of
`x^(2n+1) - x^(2n) - x² - 1` (`Barbell.stretch1_spec`).

## Proof

Let `f` fix both vertices and let `M` be its transition matrix, `μ = stretch1 n`.

* `f(S)` is a path from `0` to `1`, so it crosses the stem an odd number of times: `M[S,S] ≥ 1`.
* By irreducibility the stem has an arc to some loop `x₁`; let `c` be the vertex of `x₁`.
* Take as roots the stem and the loops away from `c` (`roots`). The `n` loops at `c` are the
  non-roots, so a shortest walk `x₁ → ⋯ → x` through them to a loop `x` with an arc into the
  roots has length `≤ n` (`Walks.exists_goodWalk_of_reach`, `Walks.exists_short_goodWalk`).
* `f(x)` is a closed path at `c` with a letter on a root, so it crosses the stem, an even number of
  times: `M[x,S] ≥ 2` (`two_le_stem`).
* The walk test vector with the single root `S` (value `1`) is `≥ 2 μ⁻ⁿ` at `x₁`, so at the root
  `(M u)(S) ≥ M[S,S] + M[S,x₁] · 2μ⁻ⁿ ≥ 1 + 2μ⁻ⁿ ≥ μ` (`stretch1_le`: `μⁿ (μ - 1) =
  (μ² + 1) / μⁿ ≤ 2` since `n ≥ 2`). `Walks.le_perronRoot_of_walks` gives `μ ≤ λ`.

In fact this shows `λ ≥` the root of `xⁿ (x - 1) = 2`, well above `stretch1 n`.
-/

namespace Barbell.B1Id

variable {n : ℕ}

/-- The loops at the vertex `c`. -/
def near (c : Bool) : (barbellGraph n 1).E → Bool
  | Sum.inl l => l.isRight == c
  | Sum.inr _ => false

/-- The roots: the stem and the loops away from `c`. The non-roots are the `n` loops at `c`. -/
def roots (n : ℕ) (c : Bool) : Finset (barbellGraph n 1).E :=
  Finset.univ.filter fun e => near c e = false

@[simp] lemma near_inl (c : Bool) (l : Fin n ⊕ Fin n) :
    near c (Sum.inl l : (barbellGraph n 1).E) = (l.isRight == c) := rfl
@[simp] lemma near_inr (c : Bool) (j : Fin 1) :
    near (n := n) c (Sum.inr j : (barbellGraph n 1).E) = false := rfl

lemma mem_roots {c : Bool} {e : (barbellGraph n 1).E} : e ∈ roots n c ↔ near c e = false := by
  simp [roots]

/-- There are `n` non-roots. -/
lemma card_nonroots (c : Bool) :
    (Finset.univ.filter fun e => e ∉ roots n c).card = n := by
  have : (Finset.univ.filter fun e => e ∉ roots n c) = Finset.univ.image
      fun i : Fin n => (Sum.inl (if c then Sum.inr i else Sum.inl i) : (barbellGraph n 1).E) := by
    ext e; rw [Finset.mem_filter, mem_roots]; rcases e with (i | i) | j <;> cases c <;> simp
  rw [this, Finset.card_image_of_injective _ (fun i j h => by cases c <;> simpa using h)]
  simp

/-- With one stem, the stem letters of a path are the letters on `S 0`. -/
lemma stems_eq (l : List (barbellGraph n 1).Letter) :
    stems l = l.countP (fun a => a.1 = S 0) := by
  unfold stems
  refine List.countP_congr fun a _ => ?_
  rcases a with ⟨x | j, b⟩
  · simp
  · simp [Subsingleton.elim j 0]


/-- A path from `0` to `1` crosses the stem an odd number of times, so a map fixing both
vertices has `M[S,S] ≥ 1`. -/
lemma one_le_SS (f : GraphMap (barbellGraph n 1)) (hv : ∀ b, f.vmap b = b) :
    1 ≤ f.transitionMatrix (S 0) (S 0) := by
  have h := stems_parity (f.isPath (S 0))
  rw [hv, hv] at h
  change stems (f.emap (S 0)) % 2 = if false = true then 0 else 1 at h
  rw [stems_eq] at h
  change 1 ≤ (f.emap (S 0)).countP (fun a => a.1 = S 0)
  simp at h
  omega

/-- A loop at `c` whose image has a letter on a root (the stem or a loop away from `c`) crosses
the stem at least twice. -/
lemma two_le_stem (f : GraphMap (barbellGraph n 1)) (hv : ∀ b, f.vmap b = b) {c : Bool}
    {x r : (barbellGraph n 1).E} (hx : x ∉ roots n c) (hr : r ∈ roots n c)
    (hxr : 0 < f.transitionMatrix x r) : 2 ≤ f.transitionMatrix x (S 0) := by
  have hx' := mem_roots.not.mp hx
  obtain ⟨l, rfl, hl⟩ : ∃ l, x = Sum.inl l ∧ l.isRight = c := by
    rcases x with l | j
    · exact ⟨l, rfl, by simpa using hx'⟩
    · simp at hx'
  have hp : (barbellGraph n 1).IsPath c c (f.emap (Sum.inl l)) := by
    have := f.isPath (Sum.inl l)
    rw [hv, hv] at this
    simpa [hl] using this
  obtain ⟨a, ha, har⟩ := List.countP_pos_iff.mp hxr
  have har' : a.1 = r := by simpa using har
  have hpos : 0 < stems (f.emap (Sum.inl l)) := by
    obtain ⟨y | j, b⟩ := a
    · refine stems_pos_of_mem hp _ ha ?_
      rw [start_inl]
      simp only at har'
      subst har'
      simpa using mem_roots.mp hr
    · exact List.countP_pos_iff.mpr ⟨_, ha, rfl⟩
  have h2 := stems_parity hp
  simp only [ite_true] at h2
  rw [stems_eq] at hpos h2
  change 2 ≤ (f.emap (Sum.inl l)).countP (fun a => a.1 = S 0)
  omega

/-- The arithmetic: `μ ≤ 1 + 2 μ⁻ⁿ` for `μ = stretch1 n`. -/
lemma stretch1_le (hn : 2 ≤ n) : stretch1 n ≤ 1 + 2 * (stretch1 n)⁻¹ ^ n := by
  obtain ⟨hμ, hμm⟩ := stretch1_spec hn
  set μ := stretch1 n
  have hμ0 : 0 < μ := by linarith
  have h2 : μ ^ 2 ≤ μ ^ n := pow_le_pow_right₀ hμ.le hn
  have hpos : 0 < μ ^ n := by positivity
  have hsq : μ ^ (2 * n) = μ ^ n * μ ^ n := by rw [two_mul, pow_add]
  rw [hsq] at hμm
  -- `μ^n (μ - 1) ≤ 2`
  have key : μ ^ n * (μ - 1) ≤ 2 := by
    by_contra h
    push Not at h
    have : 2 * μ ^ 2 < μ ^ n * (μ ^ n * (μ - 1)) := by
      calc 2 * μ ^ 2 ≤ 2 * μ ^ n := by linarith
        _ < μ ^ n * (μ ^ n * (μ - 1)) := by nlinarith
    nlinarith
  have : μ - 1 ≤ 2 * (μ ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
  rw [inv_pow]; linarith

end Barbell.B1Id

namespace Barbell

open B1Id in
/-- **`barbell1`, lower bound, id case.** If the vertex map fixes both vertices, the stretch
factor is at least `stretch1 n`. -/
theorem barbell1_lower_id {n : ℕ} (hn : 2 ≤ n) (f : GraphMap (barbellGraph n 1))
    (hf : f.IsIrreducibleTrainTrack) (h0 : f.vmap false = false) (h1 : f.vmap true = true) :
    stretch1 n ≤ f.stretchFactor hf := by
  classical
  have hv : ∀ b, f.vmap b = b := fun b => by cases b <;> assumption
  obtain ⟨hμ, -⟩ := stretch1_spec hn
  set μ := stretch1 n
  have hμ0 : 0 < μ := by linarith
  have hirr := hf.irreducible
  have hT := (isIrreducible_nat_iff_transGen f.transitionMatrix).mp hirr
  set M := f.transitionMatrix
  -- the stem has an arc to a loop `x₁`
  obtain ⟨r, hr, x₁, hx₁, hrx₁⟩ := Walks.exists_exit (R := {S 0})
    (hT (S 0) (A ⟨0, by omega⟩)) (by simp) (by simp)
  rw [Finset.mem_singleton] at hr hx₁
  subst hr
  obtain ⟨l₁, rfl⟩ : ∃ l, x₁ = Sum.inl l := by
    rcases x₁ with l | j
    · exact ⟨l, rfl⟩
    · exact absurd (by simp [Subsingleton.elim j 0]) hx₁
  set c := l₁.isRight
  have hx₁R : (Sum.inl l₁ : (barbellGraph n 1).E) ∉ roots n c := by rw [mem_roots]; simp [c]
  have hSR : (S 0 : (barbellGraph n 1).E) ∈ roots n c := by rw [mem_roots]; rfl
  -- a short walk through the loops at `c` to a loop with an arc into the roots
  obtain ⟨w, hw⟩ := Walks.exists_goodWalk_of_reach hx₁R hSR (hT _ (S 0))
  obtain ⟨P, ⟨hPh, hPc, hPR, x, hPl, r, hr, hxr⟩, hPlen⟩ := Walks.exists_short_goodWalk hw
  rw [card_nonroots] at hPlen
  have hPne : P ≠ [] := by rintro rfl; simp at hPh
  have hxR : x ∉ roots n c := hPR x (List.mem_of_getLast? hPl)
  have hx2 : 2 ≤ M x (S 0) := two_le_stem f hv hxR hr hxr
  -- the walk test vector with the single root `S`
  set R : Finset (barbellGraph n 1).E := {S 0}
  set p : (barbellGraph n 1).E → ℝ := fun _ => 1
  have hp : ∀ t ∈ R, 0 ≤ p t := fun _ _ => zero_le_one
  have hPR' : ∀ y ∈ P, y ∉ R := fun y hy => by
    have := hPR y hy
    rintro h
    rw [Finset.mem_singleton] at h
    exact this (h ▸ hSR)
  have hx₁R' : (Sum.inl l₁ : (barbellGraph n 1).E) ∉ R := by simp [R]
  unfold GraphMap.stretchFactor
  refine Walks.le_perronRoot_of_walks (W := {P}) hirr hμ0 hp (S 0) (by simp [R])
    (by simp [p]) (by simpa using hPc) (by simpa using hPR') ?_
  intro s hs
  rw [Finset.mem_singleton] at hs
  subst hs
  set u := Walks.walkVec M R p μ {P}
  have hu0 : ∀ t, 0 ≤ u t := Walks.walkVec_nonneg hp hμ0
  have huS : u (S 0) = 1 := by simp [u, Walks.walkVec, R, p]
  -- `u x₁ ≥ 2 μ⁻ⁿ`
  have hux₁ : 2 * μ⁻¹ ^ n ≤ u (Sum.inl l₁) := by
    have h1 := Walks.le_term (A := M) hp hμ.le hPl hPlen
    have h2 := Walks.term_le_walkVec (A := M) (W := {P}) hp hμ0 hx₁R' (by simp) hPne hPh
    have h3 : Walks.rootVal M R p x = M x (S 0) := by simp [Walks.rootVal, R, p]
    rw [h3] at h1
    have hx2' : (2 : ℝ) ≤ M x (S 0) := by exact_mod_cast hx2
    have : 0 ≤ μ⁻¹ ^ n := by positivity
    nlinarith
  -- the row of `S`
  have hrow : (M (S 0) (S 0) : ℝ) * u (S 0) + M (S 0) (Sum.inl l₁) * u (Sum.inl l₁) ≤
      ((M.map (Nat.cast : ℕ → ℝ)) *ᵥ u) (S 0) := by
    have hne : (S 0 : (barbellGraph n 1).E) ≠ Sum.inl l₁ := by simp
    have key : ∑ j ∈ ({S 0, Sum.inl l₁} : Finset (barbellGraph n 1).E), (M (S 0) j : ℝ) * u j ≤
        ∑ j, (M (S 0) j : ℝ) * u j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (hu0 j)
    rw [Finset.sum_pair hne] at key
    simpa [mulVec, dotProduct] using key
  have hSS : (1 : ℝ) ≤ M (S 0) (S 0) := by exact_mod_cast one_le_SS f hv
  have hSx : (1 : ℝ) ≤ M (S 0) (Sum.inl l₁) := by exact_mod_cast hrx₁
  have hμle := stretch1_le hn
  rw [huS] at hrow
  have hpS : p (S 0) = 1 := rfl
  rw [hpS, mul_one]
  have : 0 ≤ u (Sum.inl l₁) := hu0 _
  nlinarith

end Barbell
