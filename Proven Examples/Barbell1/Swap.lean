import «Proven Examples».Barbell2

open Matrix TrainTrack

/-!
# `barbell1`: the lower bound when the vertex map swaps the two vertices

`barbell1 n = barbellGraph n 1`: `n` loops `Aᵢ` at `0` (= `false`), `n` loops `Bᵢ` at `1`
(= `true`), one stem `S` from `0` to `1`. `stretch1 n` is the root `> 1` of
`x^(2n+1) - x^(2n) - x² - 1` (`Barbell.stretch1_spec`).

## Proof

Let `f` swap the two vertices, `M` its transition matrix and `μ = stretch1 n`, so that
`μ^(2n) (μ - 1) = μ² + 1`. The bound is tight: `Barbell.map1` attains it, and the test vector
below is its Perron eigenvector.

* `f(S)` runs from `1` to `0`, so `M[S,S]` is odd (`one_le_SS`). A loop maps to a closed path at
  the other vertex, so `M[x,S]` is even (`even_stem`).
* **Roots**: the edges whose image crosses the stem, `R = {S} ∪ T`. A non-root is a loop whose
  image is a word in the loops at the other vertex (`arc_of_nonroot`): its arcs switch sides.
  Let `m` be the number of non-roots. A loop `t ∈ T` has `M[t,S] ≥ 2` and a *far* letter, a loop
  at its own vertex (`far_letter`: after the first stem crossing the reduced path must continue
  with such a loop).
* **Test vector** (`Walks.walkVec`): `1` on `S`, `(μ - 1) μ^m` on `T`. A shortest walk of length
  `ℓ ≤ m` from a non-root to `T` gives it the value `≥ (μ - 1) μ^(m - ℓ) ≥ μ - 1`. So every loop
  has value `≥ μ - 1`, and the row of `S` holds: `M[S,S] + (μ - 1) ≥ μ`.
* **Row of `t ∈ T`, `|T| ≥ 2`**: `m ≤ 2n - 2`, and `μ (μ - 1) μ^m ≤ (μ - 1) μ^(2n-1) ≤ μ + 1 ≤
  M[t,S] + (value of the far letter)`.
* **Row of `t`, `T = {t}`** (`m = 2n - 1`): now `μ (μ - 1) μ^m = μ² + 1`, which needs
  `M[t,S] ≥ 2`, a far letter `y` of value `≥ (μ - 1) μ` and a near letter of value `≥ μ - 1`.
  - Along the walk from `y` every arc switches sides, so the walk has even length (`side_walk`),
    at most `2n - 2`: the value of `y` is `≥ (μ - 1) μ`.
  - The near letter comes from homology (`near_letter`): otherwise the images of `t` and of the
    `n` loops at the other vertex miss those `n` loops, so on their coordinates the image of `H₁`
    is spanned by the `n - 1` rows of the remaining loops at the vertex of `t`, contradicting
    surjectivity on `H₁` (`GraphMap.cycles_bijOn`).

`Walks.le_perronRoot_of_walks` then gives `μ ≤ λ`. The train track property is not used.
-/

namespace Barbell.B1Swap

variable {n : ℕ}

/-- With one stem, the stem letters of a path are the letters on `S 0`. -/
lemma stems_eq (l : List (barbellGraph n 1).Letter) :
    stems l = l.countP (fun a => a.1 = S 0) := by
  unfold stems
  refine List.countP_congr fun a _ => ?_
  rcases a with ⟨x | j, b⟩
  · simp
  · simp [Subsingleton.elim j 0]

/-- The side of an edge: the vertex of a loop (and `false` for the stem). -/
def side : (barbellGraph n 1).E → Bool
  | Sum.inl l => l.isRight
  | Sum.inr _ => false

@[simp] lemma side_inl (l : Fin n ⊕ Fin n) : side (Sum.inl l : (barbellGraph n 1).E) = l.isRight :=
  rfl

variable (f : GraphMap (barbellGraph n 1))

/-- The stem column counts stem letters. -/
lemma stem_col (e : (barbellGraph n 1).E) : f.transitionMatrix e (S 0) = stems (f.emap e) :=
  (stems_eq _).symm

/-- A loop maps to a closed path at the other vertex. -/
lemma loop_path (hv : ∀ b, f.vmap b = !b) (l : Fin n ⊕ Fin n) :
    (barbellGraph n 1).IsPath (!l.isRight) (!l.isRight) (f.emap (Sum.inl l)) := by
  have := f.isPath (Sum.inl l)
  rw [hv, hv] at this
  exact this

/-- The stem crosses itself an odd number of times. -/
lemma one_le_SS (hv : ∀ b, f.vmap b = !b) : 1 ≤ f.transitionMatrix (S 0) (S 0) := by
  have h := stems_parity (f.isPath (S 0))
  rw [hv, hv] at h
  rw [stem_col]
  simp at h
  omega

/-- A loop crosses the stem an even number of times. -/
lemma even_stem (hv : ∀ b, f.vmap b = !b) (l : Fin n ⊕ Fin n) :
    f.transitionMatrix (Sum.inl l) (S 0) % 2 = 0 := by
  have h := stems_parity (loop_path f hv l)
  rw [stem_col]
  simpa using h

/-- The image of a loop that does not cross the stem uses only loops on the other side. -/
lemma arc_of_nonroot (hv : ∀ b, f.vmap b = !b) {l : Fin n ⊕ Fin n}
    (h0 : f.transitionMatrix (Sum.inl l) (S 0) = 0) {e : (barbellGraph n 1).E}
    (he : 0 < f.transitionMatrix (Sum.inl l) e) :
    ∃ l', e = Sum.inl l' ∧ l'.isRight = !l.isRight := by
  obtain ⟨a, ha, hae⟩ := List.countP_pos_iff.mp he
  have hae' : a.1 = e := by simpa using hae
  rw [stem_col] at h0
  obtain ⟨x | j, b⟩ := a
  · refine ⟨x, hae'.symm, ?_⟩
    by_contra hx
    have := stems_pos_of_mem (loop_path f hv l) _ ha (by rw [start_inl]; exact hx)
    omega
  · have : 0 < stems (f.emap (Sum.inl l)) := List.countP_pos_iff.mpr ⟨_, ha, rfl⟩
    omega

/-- A reduced closed path that crosses the stem has a letter on a loop at the far vertex. -/
lemma exists_far : ∀ {u w : Bool} {l : List (barbellGraph n 1).Letter},
    (barbellGraph n 1).IsPath u w l → FreeGroup.IsReduced l → w = u → 0 < stems l →
    ∃ x : Fin n ⊕ Fin n, ∃ b, (Sum.inl x, b) ∈ l ∧ x.isRight = !u
  | u, w, [], _, _, _, hs => by simp [stems] at hs
  | u, w, a :: l, hp, hr, hwu, hs => by
    obtain ⟨hst, hp'⟩ := hp
    rcases a with ⟨x | j, β⟩
    · rw [start_inl] at hst
      rw [finish_inl, hst] at hp'
      have hs' : 0 < stems l := by simpa [stems, List.countP_cons] using hs
      obtain ⟨y, b, hy, hyr⟩ := exists_far hp' hr.tail hwu hs'
      exact ⟨y, b, List.mem_cons_of_mem _ hy, hyr⟩
    · rw [start_inr] at hst
      rw [finish_inr] at hp'
      rcases l with _ | ⟨c, l⟩
      · simp at hp'
        subst hwu hst
        cases β <;> simp at hp'
      · obtain ⟨hc, -⟩ := hp'
        rcases c with ⟨y | k, γ⟩
        · rw [start_inl] at hc
          exact ⟨y, γ, by simp, by rw [hc, ← hst]; simp⟩
        · rw [start_inr] at hc
          have hβγ : β = γ := FreeGroup.isReduced_cons_cons.mp hr |>.1
            (by simp [Subsingleton.elim j k])
          subst hβγ
          cases β <;> simp at hc

/-- A loop whose image crosses the stem has a far letter: a loop on its own side. -/
lemma far_letter (hv : ∀ b, f.vmap b = !b) {l : Fin n ⊕ Fin n}
    (h : 0 < f.transitionMatrix (Sum.inl l) (S 0)) :
    ∃ l', l'.isRight = l.isRight ∧ 0 < f.transitionMatrix (Sum.inl l) (Sum.inl l') := by
  rw [stem_col] at h
  obtain ⟨x, b, hx, hxr⟩ := exists_far (loop_path f hv l) (f.isReduced _) rfl h
  refine ⟨x, by simpa using hxr, List.countP_pos_iff.mpr ⟨_, hx, by simp⟩⟩

/-- A cycle has no stem coordinate. -/
lemma cycle_S {z : (barbellGraph n 1).E → ℤ} (hz : z ∈ (barbellGraph n 1).cycles) :
    z (S 0) = 0 := by
  have h := congrFun hz false
  simp [Graph.boundary, Fintype.sum_sum_type] at h
  exact h


/-- The loops at the vertex `c`. -/
def loopsAt (n : ℕ) (c : Bool) : Finset (barbellGraph n 1).E :=
  Finset.univ.filter fun e => e.isLeft ∧ side e = c

lemma mem_loopsAt {c : Bool} {e : (barbellGraph n 1).E} :
    e ∈ loopsAt n c ↔ ∃ l, e = Sum.inl l ∧ l.isRight = c := by
  rcases e with l | j <;> simp [loopsAt]

lemma card_loopsAt (c : Bool) : (loopsAt n c).card = n := by
  have : loopsAt n c = Finset.univ.image
      fun i : Fin n => (Sum.inl (if c then Sum.inr i else Sum.inl i) : (barbellGraph n 1).E) := by
    ext e; rcases e with (i | i) | j <;> cases c <;> simp [loopsAt]
  rw [this, Finset.card_image_of_injective _ (fun i j h => by cases c <;> simpa using h)]
  simp

/-- The signed count of a letter with no occurrence is zero. -/
lemma signedMatrix_eq_zero {e t : (barbellGraph n 1).E} (h : f.transitionMatrix e t = 0) :
    f.signedMatrix e t = 0 := by
  have := ((barbellGraph n 1).signedVec_bound (f.emap e) t).1
  change (f.emap e).countP (fun a => a.1 = t) = 0 at h
  rw [h, Nat.cast_zero] at this
  exact abs_nonpos_iff.mp this

/-- **Rank count.** If `t` is the only loop whose image crosses the stem, then `f(t)` has a letter
on a loop at the other vertex. Otherwise the images of the `n` loops at `!t` and of `t` miss the
`n` loops at `!t`, so on these coordinates the image of `H₁` is spanned by the `n - 1` rows of the
other loops at `t`, against surjectivity on `H₁`. -/
lemma near_letter (hf : f.IsHomotopyEquiv) (hv : ∀ b, f.vmap b = !b) (t : Fin n ⊕ Fin n)
    (honly : ∀ l : Fin n ⊕ Fin n, l ≠ t → f.transitionMatrix (Sum.inl l) (S 0) = 0) :
    ∃ l : Fin n ⊕ Fin n, l.isRight = !t.isRight ∧
      0 < f.transitionMatrix (Sum.inl t) (Sum.inl l) := by
  classical
  by_contra hno
  push Not at hno
  have hn : 0 < n := by rcases t with i | i <;> exact i.pos
  set K := loopsAt n (!t.isRight) with hKdef
  set X := (loopsAt n t.isRight).erase (Sum.inl t) with hXdef
  have hK : K.card = n := card_loopsAt _
  have hX : X.card = n - 1 := by
    rw [hXdef, Finset.card_erase_of_mem (mem_loopsAt.mpr ⟨t, rfl, rfl⟩), card_loopsAt]
  let v : (barbellGraph n 1).E → ((barbellGraph n 1).E → ℚ) :=
    fun e j => if j ∈ K then (f.signedMatrix e j : ℚ) else 0
  have hv0 : ∀ e ∉ X, e ≠ S 0 → v e = 0 := by
    intro e heX heS
    obtain ⟨l, rfl⟩ : ∃ l, e = Sum.inl l := by
      rcases e with l | j
      · exact ⟨l, rfl⟩
      · exact absurd (by simp [Subsingleton.elim j 0]) heS
    funext j
    simp only [v, Pi.zero_apply]
    split_ifs with hj
    · obtain ⟨l', rfl, hl'⟩ := mem_loopsAt.mp hj
      rw [signedMatrix_eq_zero f, Int.cast_zero]
      by_cases hlt : l = t
      · subst hlt; exact Nat.le_zero.mp (hno l' hl')
      · by_contra hpos
        obtain ⟨l'', h1, h2⟩ := arc_of_nonroot f hv (honly l hlt) (Nat.pos_of_ne_zero hpos)
        simp only [Sum.inl.injEq] at h1
        subst h1
        have hside : l.isRight ≠ t.isRight := fun h =>
          heX (Finset.mem_erase.mpr ⟨by simpa using hlt, mem_loopsAt.mpr ⟨l, rfl, h⟩⟩)
        rw [hl'] at h2
        cases hl : l.isRight <;> cases ht : t.isRight <;> simp_all
    · rfl
  have hspan : ∀ k ∈ K, (Pi.single k (1 : ℚ) : (barbellGraph n 1).E → ℚ) ∈
      Submodule.span ℚ ((X.image v : Finset _) : Set ((barbellGraph n 1).E → ℚ)) := by
    intro k hk
    obtain ⟨x, rfl, hx⟩ := mem_loopsAt.mp hk
    have hl : (barbellGraph n 1).IsPath x.isRight x.isRight [(Sum.inl x, true)] :=
      ⟨start_inl x true, finish_inl x true⟩
    have hcyc : (barbellGraph n 1).signedVec [(Sum.inl x, true)] ∈ (barbellGraph n 1).cycles := by
      change (barbellGraph n 1).boundary _ = 0
      rw [Graph.boundary_signedVec hl, sub_self]
    obtain ⟨z, hzc, hz⟩ := (f.cycles_bijOn hf).surjOn hcyc
    have hz' : z ᵥ* f.signedMatrix = (barbellGraph n 1).signedVec [(Sum.inl x, true)] := hz
    have hzS : z (S 0) = 0 := cycle_S hzc
    have key : ∑ e ∈ X, (z e : ℚ) • v e = Pi.single (Sum.inl x) 1 := by
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_subset (Finset.subset_univ X) (f := fun e => ((z e : ℚ) • v e) j)
        (fun e _ he => by
          by_cases heS : e = S 0
          · subst heS; simp [hzS]
          · simp only; rw [hv0 e he heS, smul_zero, Pi.zero_apply])]
      simp only [Pi.smul_apply, smul_eq_mul, v]
      split_ifs with hj
      · have h := congrFun hz' j
        simp only [Matrix.vecMul, dotProduct] at h
        have h' : ((∑ e, z e * f.signedMatrix e j : ℤ) : ℚ) =
            (((barbellGraph n 1).signedVec [(Sum.inl x, true)] j : ℤ) : ℚ) := by rw [h]
        push_cast at h'
        rw [h']
        simp [Graph.signedVec, Pi.single_apply]
      · have hjk : j ≠ Sum.inl x := fun h => hj (h ▸ hk)
        simp [hjk]
    rw [← key]
    exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _
      (Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨e, he, rfl⟩))
  have hli : LinearIndependent ℚ
      (fun k : K => (Pi.single (k : (barbellGraph n 1).E) (1 : ℚ) : (barbellGraph n 1).E → ℚ)) := by
    have := (Pi.basisFun ℚ (barbellGraph n 1).E).linearIndependent.comp
      (Subtype.val : K → (barbellGraph n 1).E) Subtype.val_injective
    simpa [Function.comp_def] using this
  have h1 := finrank_span_eq_card hli
  have h2 : Submodule.span ℚ (Set.range
      (fun k : K => (Pi.single (k : (barbellGraph n 1).E) (1 : ℚ) : (barbellGraph n 1).E → ℚ))) ≤
      Submodule.span ℚ ((X.image v : Finset _) : Set ((barbellGraph n 1).E → ℚ)) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hspan k k.2)
  have h3 := Submodule.finrank_mono h2
  have h4 := finrank_span_finset_le_card (R := ℚ) (X.image v)
  have h5 := Finset.card_image_le (s := X) (f := v)
  rw [h1, Fintype.card_coe, hK] at h3
  have := h3.trans (h4.trans h5)
  omega

/-- Along a walk whose arcs all switch sides, the ends are on the same side iff the walk has an odd
number of vertices. -/
lemma side_walk {ι : Type*} {r : ι → ι → Prop} (s : ι → Bool) (Q : ι → Prop)
    (hr : ∀ x y, Q x → r x y → s y = !s x) :
    ∀ (w : List ι) (a x : ι), w.head? = some a → w.getLast? = some x → w.IsChain r →
      (∀ y ∈ w, Q y) → (s x = s a ↔ Odd w.length)
  | [], a, x, h, _, _, _ => by simp at h
  | [b], a, x, ha, hx, _, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at ha hx
    subst ha hx; simp
  | b :: c :: l, a, x, ha, hx, hc, hQ => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.getLast?_cons_cons] at hx
    have ih := side_walk s Q hr (c :: l) c x rfl hx hc.tail
      (fun y hy => hQ y (List.mem_cons_of_mem _ hy))
    have hbc := hr b c (hQ b (by simp)) (List.isChain_cons_cons.mp hc).1
    simp only [List.length_cons] at ih ⊢
    rw [hbc] at ih
    have e1 : Odd (l.length + 1 + 1) ↔ ¬ Odd (l.length + 1) := Nat.odd_add_one
    rw [e1]
    revert ih
    cases s x <;> cases s b <;> simp [Nat.not_odd_iff_even]

end Barbell.B1Swap

namespace Barbell

open B1Swap in
/-- **`barbell1`, lower bound, swap case.** -/
theorem barbell1_lower_swap {n : ℕ} (hn : 2 ≤ n) (f : GraphMap (barbellGraph n 1))
    (hf : f.IsIrreducibleTrainTrack) (h0 : f.vmap false = true) (h1 : f.vmap true = false) :
    stretch1 n ≤ f.stretchFactor hf := by
  classical
  have hv : ∀ b, f.vmap b = !b := fun b => by cases b <;> assumption
  obtain ⟨hμ, hμm⟩ := stretch1_spec hn
  set μ := stretch1 n with hμdef
  have hμ0 : 0 < μ := by linarith
  have hirr := hf.irreducible
  have hT := (isIrreducible_nat_iff_transGen f.transitionMatrix).mp hirr
  set M := f.transitionMatrix with hM
  -- the roots: the edges whose image crosses the stem
  set R : Finset (barbellGraph n 1).E := Finset.univ.filter fun e => 0 < M e (S 0) with hRdef
  have hmemR : ∀ e, e ∈ R ↔ 0 < M e (S 0) := fun e => by simp [hRdef]
  have hSR : (S 0 : (barbellGraph n 1).E) ∈ R := (hmemR _).mpr (one_le_SS f hv)
  set m := (Finset.univ.filter fun e => e ∉ R).card with hmdef
  have hcardE : Fintype.card (barbellGraph n 1).E = 2 * n + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]; ring
  -- a non-root is a loop, and its arcs switch sides
  have hnr : ∀ x y, x ∉ R → 0 < M x y →
      ∃ l l', x = Sum.inl l ∧ y = Sum.inl l' ∧ l'.isRight = !l.isRight := by
    intro x y hx hxy
    obtain ⟨l, rfl⟩ : ∃ l, x = Sum.inl l := by
      rcases x with l | j
      · exact ⟨l, rfl⟩
      · exact absurd (show (Sum.inr j : (barbellGraph n 1).E) ∈ R by
          rw [Subsingleton.elim j 0]; exact hSR) hx
    have h0 : M (Sum.inl l) (S 0) = 0 := by
      by_contra h; exact hx ((hmemR _).mpr (Nat.pos_of_ne_zero h))
    obtain ⟨l', rfl, hl'⟩ := arc_of_nonroot f hv h0 hxy
    exact ⟨l, l', rfl, rfl, hl'⟩
  -- short walks from the non-roots
  have hwalk : ∀ a, a ∉ R → ∃ w, Walks.GoodWalk M R (fun x => ∃ r ∈ R, 0 < M x r) a w ∧
      w.length ≤ m := by
    intro a ha
    obtain ⟨w, hw⟩ := Walks.exists_goodWalk_of_reach ha hSR (hT a (S 0))
    exact Walks.exists_short_goodWalk hw
  choose! P hP using hwalk
  set W := (Finset.univ.filter fun e => e ∉ R).image P with hWdef
  set p : (barbellGraph n 1).E → ℝ := fun e => if e = S 0 then 1 else (μ - 1) * μ ^ m
    with hpdef
  have hpos : 0 ≤ (μ - 1) * μ ^ m := mul_nonneg (by linarith) (by positivity)
  have hp : ∀ t ∈ R, 0 ≤ p t := fun t _ => by
    simp only [hpdef]; split_ifs
    · norm_num
    · exact hpos
  set u := Walks.walkVec M R p μ W with hudef
  have hu0 : ∀ j, 0 ≤ u j := Walks.walkVec_nonneg hp hμ0
  have huR : ∀ t ∈ R, u t = p t := fun t ht => by simp [hudef, Walks.walkVec, ht]
  have hpL : ∀ t, t ≠ S 0 → p t = (μ - 1) * μ ^ m := fun t ht => by simp [hpdef, ht]
  -- the value at a non-root
  have hval : ∀ a, a ∉ R → ∀ j : ℕ, (P a).length + j ≤ m → (μ - 1) * μ ^ j ≤ u a := by
    intro a ha j hj
    obtain ⟨⟨hh, -, hR', x, hx, r, hr, hxr⟩, -⟩ := hP a ha
    have hne : P a ≠ [] := by rintro h; rw [h] at hh; simp at hh
    have hmem : P a ∈ W := Finset.mem_image.mpr ⟨a, by simpa using ha, rfl⟩
    have h1 := Walks.le_term (A := M) (R := R) hp hμ.le hx (le_refl (P a).length)
    have h2 := Walks.term_le_walkVec (A := M) (W := W) hp hμ0 ha hmem hne hh
    have hxR : x ∉ R := hR' x (List.mem_of_getLast? hx)
    have hrS : r ≠ S 0 := by rintro rfl; exact hxR ((hmemR x).mpr hxr)
    have h3 : (μ - 1) * μ ^ m ≤ Walks.rootVal M R p x := by
      have h5 : (M x r : ℝ) * p r ≤ Walks.rootVal M R p x :=
        Finset.single_le_sum (f := fun t => (M x t : ℝ) * p t)
          (fun t ht => mul_nonneg (Nat.cast_nonneg _) (hp t ht)) hr
      have hxr' : (1 : ℝ) ≤ M x r := by exact_mod_cast hxr
      rw [hpL r hrS] at h5
      nlinarith
    have h4 : μ ^ j ≤ μ⁻¹ ^ (P a).length * μ ^ m := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ hμ.le (by omega)
    calc (μ - 1) * μ ^ j ≤ (μ - 1) * (μ⁻¹ ^ (P a).length * μ ^ m) :=
          mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = μ⁻¹ ^ (P a).length * ((μ - 1) * μ ^ m) := by ring
      _ ≤ μ⁻¹ ^ (P a).length * Walks.rootVal M R p x :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := h1.trans h2
  -- every loop has value at least `μ - 1`
  have hge : ∀ e, e ≠ S 0 → μ - 1 ≤ u e := by
    intro e he
    by_cases heR : e ∈ R
    · rw [huR e heR, hpL e he]
      have : 1 ≤ μ ^ m := one_le_pow₀ hμ.le
      nlinarith
    · have := hval e heR 0 (by simpa using (hP e heR).2)
      simpa using this
  -- the root rows are bounded below by partial sums
  have hrow : ∀ (r : (barbellGraph n 1).E) (s : Finset (barbellGraph n 1).E),
      ∑ j ∈ s, (M r j : ℝ) * u j ≤ ((M.map (Nat.cast : ℕ → ℝ)) *ᵥ u) r := by
    intro r s
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun j _ _ => mul_nonneg (Nat.cast_nonneg (M r j)) (hu0 j))
    simpa only [mulVec, dotProduct, Matrix.map_apply] using this
  -- some loop is a root, so `m ≤ 2n - 1`
  have hcard2 : ∀ t ∈ R, t ≠ S 0 → m ≤ 2 * n - 1 := by
    intro t ht htS
    have hsub : (Finset.univ.filter fun e => e ∉ R) ⊆ (Finset.univ.erase (S 0)).erase t := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => he (h ▸ ht), fun h => he (h ▸ hSR)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htS, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardE] at this
    omega
  unfold GraphMap.stretchFactor
  refine Walks.le_perronRoot_of_walks (W := W) hirr hμ0 hp (S 0) hSR (by simp [hpdef]) ?_ ?_ ?_
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact (hP a (by simpa using ha)).1.2.1
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    exact (hP a (by simpa using ha)).1.2.2.1
  intro r hr
  show μ * p r ≤ ((M.map (Nat.cast : ℕ → ℝ)) *ᵥ u) r
  have huS : u (S 0) = 1 := by rw [huR _ hSR]; simp [hpdef]
  by_cases hrS : r = S 0
  · -- the row of the stem
    subst hrS
    obtain ⟨r', hr', y, hy, hry⟩ := Walks.exists_exit (A := M) (R := {S 0})
      (hT (S 0) (A ⟨0, by omega⟩)) (by simp) (by simp)
    rw [Finset.mem_singleton] at hr' hy
    subst hr'
    have key := hrow (S 0) {S 0, y}
    rw [Finset.sum_pair (Ne.symm hy), huS] at key
    have hSS : (1 : ℝ) ≤ M (S 0) (S 0) := by exact_mod_cast one_le_SS f hv
    have hSy : (1 : ℝ) ≤ M (S 0) y := by exact_mod_cast hry
    have huy := hge y hy
    have : μ * p (S 0) = μ := by simp [hpdef]
    rw [this]
    nlinarith
  -- the row of a loop `t = r` crossing the stem
  obtain ⟨l, rfl⟩ : ∃ l, r = Sum.inl l := by
    rcases r with l | j
    · exact ⟨l, rfl⟩
    · exact absurd (by simp [Subsingleton.elim j 0]) hrS
  have hrM := (hmemR _).mp hr
  have h2S : (2 : ℝ) ≤ M (Sum.inl l) (S 0) := by
    have := even_stem f hv l
    rw [← hM] at this
    exact_mod_cast (show 2 ≤ M (Sum.inl l) (S 0) by omega)
  obtain ⟨l', hl'side, hl'⟩ := far_letter f hv hrM
  have hy : (Sum.inl l' : (barbellGraph n 1).E) ≠ S 0 := by simp
  rw [hpL _ hrS]
  have hm := hcard2 _ hr hrS
  have hq : μ ^ (2 * n) = μ * μ ^ (2 * n - 1) := by rw [← pow_succ']; congr 1; omega
  rcases Nat.lt_or_ge m (2 * n - 1) with hlt | hge2
  · -- at least two loops cross the stem
    have key := hrow (Sum.inl l) {S 0, Sum.inl l'}
    rw [Finset.sum_pair (Ne.symm hy), huS] at key
    have h1y : (1 : ℝ) ≤ M (Sum.inl l) (Sum.inl l') := by exact_mod_cast hl'
    have huy := hge _ hy
    have hA : μ * μ ^ m ≤ μ ^ (2 * n - 1) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hμ.le (by omega)
    have e1 : (μ - 1) * μ ^ (2 * n - 1) ≤ μ + 1 := by
      have : μ * ((μ - 1) * μ ^ (2 * n - 1)) ≤ μ * (μ + 1) := by
        rw [hq] at hμm; nlinarith
      exact le_of_mul_le_mul_left this hμ0
    have e2 : μ * ((μ - 1) * μ ^ m) ≤ (μ - 1) * μ ^ (2 * n - 1) := by
      have := mul_le_mul_of_nonneg_left hA (show 0 ≤ μ - 1 by linarith)
      linarith
    have e3 : μ - 1 ≤ (M (Sum.inl l) (Sum.inl l') : ℝ) * u (Sum.inl l') := by
      nlinarith [hu0 (Sum.inl l')]
    linarith
  · -- only `t` crosses the stem
    have hm' : m = 2 * n - 1 := le_antisymm hm hge2
    have honly : ∀ l₂ : Fin n ⊕ Fin n, l₂ ≠ l → M (Sum.inl l₂) (S 0) = 0 := by
      intro l₂ hl₂
      by_contra h
      have hR2 : (Sum.inl l₂ : (barbellGraph n 1).E) ∈ R := (hmemR _).mpr (Nat.pos_of_ne_zero h)
      have hsub : (Finset.univ.filter fun e => e ∉ R) ⊆
          ((Finset.univ.erase (S 0)).erase (Sum.inl l)).erase (Sum.inl l₂) := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => he (h ▸ hR2), fun h => he (h ▸ hr), fun h => he (h ▸ hSR)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp [hl₂]), Finset.card_erase_of_mem (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardE] at this
      omega
    obtain ⟨l'', hl''side, hl''⟩ := near_letter f hf.homotopyEquiv hv l honly
    have hz : (Sum.inl l'' : (barbellGraph n 1).E) ≠ S 0 := by simp
    have hyz : (Sum.inl l' : (barbellGraph n 1).E) ≠ Sum.inl l'' := by
      intro h
      simp only [Sum.inl.injEq] at h
      subst h
      rw [hl'side] at hl''side
      revert hl''side
      cases l.isRight <;> decide
    -- the far letter has value at least `(μ - 1) μ`
    have hfar : (μ - 1) * μ ≤ u (Sum.inl l') := by
      by_cases hll : l' = l
      · subst hll
        rw [huR _ hr, hpL _ hrS, hm']
        have : μ ^ 1 ≤ μ ^ (2 * n - 1) := pow_le_pow_right₀ hμ.le (by omega)
        nlinarith
      · have hyR : (Sum.inl l' : (barbellGraph n 1).E) ∉ R := by
          intro h
          have := (hmemR _).mp h
          rw [honly l' hll] at this
          exact lt_irrefl _ this
        obtain ⟨⟨hh, hc, hR', x, hx, r₂, hr₂, hxr₂⟩, hlen⟩ := hP _ hyR
        have hxR : x ∉ R := hR' x (List.mem_of_getLast? hx)
        obtain ⟨lx, l₂, rfl, rfl, hside2⟩ := hnr x r₂ hxR hxr₂
        have hl₂ : l₂ = l := by
          by_contra h
          have := honly l₂ h
          rw [hmemR] at hr₂
          omega
        subst hl₂
        have hpar := side_walk (r := fun a b => 0 < M a b) side (· ∉ R)
          (fun a b ha hab => by
            obtain ⟨la, lb, rfl, rfl, hab'⟩ := hnr a b ha hab
            simpa using hab') _ _ _ hh hx hc hR'
        simp only [side_inl] at hpar
        have hodd : ¬ Odd (P (Sum.inl l')).length := by
          rw [← hpar, hl'side, hside2]
          cases lx.isRight <;> simp
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
        have := hval _ hyR 1 (by omega)
        simpa using this
    have key := hrow (Sum.inl l) {S 0, Sum.inl l', Sum.inl l''}
    rw [Finset.sum_insert (by simp [hy.symm, hz.symm]), Finset.sum_pair hyz, huS] at key
    have h1y : (1 : ℝ) ≤ M (Sum.inl l) (Sum.inl l') := by exact_mod_cast hl'
    have h1z : (1 : ℝ) ≤ M (Sum.inl l) (Sum.inl l'') := by exact_mod_cast hl''
    have huz := hge _ hz
    rw [hm']
    have e1 : μ * ((μ - 1) * μ ^ (2 * n - 1)) = μ ^ 2 + 1 := by rw [← hμm, hq]; ring
    have e3 : (μ - 1) * μ ≤ (M (Sum.inl l) (Sum.inl l') : ℝ) * u (Sum.inl l') := by
      nlinarith [hu0 (Sum.inl l')]
    have e4 : μ - 1 ≤ (M (Sum.inl l) (Sum.inl l'') : ℝ) * u (Sum.inl l'') := by
      nlinarith [hu0 (Sum.inl l'')]
    nlinarith

end Barbell
