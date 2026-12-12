import BestvinaHandel.Directions

/-!
# The fold-chain argument

This file proves the heart of Bestvina–Handel's Theorem 1.7 (pp. 16–17): a chain configuration
(`IsChain`: a clean representative with Perron root `Λ > 1` and a valence-two vertex `P` whose two
directions `a, b` satisfy `Df^n a = Df^n b`) yields a clean representative with smaller Perron root.

The proof folds the chain from its far end: with `c = Df^{n-1} a` and `c' = Df^{n-1} b`, we cut `c`
and `c'` (subdividing) so that their initial segments have the same image, and fold these segments.
Either the Perron root drops, or we obtain a chain configuration with `n - 1`. At `n = 1` the fold
happens at `P` and leaves it with valence one, so the Perron root drops. Before cutting, an oriented
edge ending at `P` is *lengthened* (by subdividing further along its forward orbit, possible since
`Λ > 1`), so that the folded segments never end at `P`.

## Main results

* `GraphMap.exists_split`: cutting the image of an oriented edge by a subdivision
* `IsCleanRep.exists_long`: when `Λ > 1`, some `Df`-iterate of any oriented edge has a long image
* `lengthen`, `chain_step`, `chain`
-/

namespace TrainTrack

open PathMap Subdivision

namespace GraphMap

variable {G : Graph} {f : GraphMap G}

lemma SubdivisionPoint.cut_head {e : G.E} (p : f.SubdivisionPoint e) (a : G.Letter) :
    ∃ l, p.cut a = f.Df a :: l := by
  obtain ⟨Y, hY⟩ := p.cut_prefix a
  obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons a
  obtain ⟨x, m, hxm⟩ := List.exists_cons_of_ne_nil (p.cut_ne_nil a)
  rw [hl, hxm] at hY
  rw [hxm, (List.cons.inj hY).1]
  exact ⟨m, rfl⟩

/-- Cutting the image of an oriented edge: a splitting `f(c) = X Y` is realized by subdividing the
edge of `c`, so that the initial half of `c` crosses `X` and the initial half of `c⁻¹` crosses
`Y⁻¹`. -/
lemma exists_split (f : GraphMap G) (c : G.Letter) {X Y : List G.Letter}
    (h : f.toPathMap.letterImage c = X ++ Y) (hX : X ≠ []) (hY : Y ≠ []) :
    ∃ p : f.SubdivisionPoint c.1, p.cut c = X ∧ p.cut (c.1, !c.2) = FreeGroup.invRev Y := by
  rcases c with ⟨e, b⟩
  cases b
  · have h' : f.emap e = FreeGroup.invRev Y ++ FreeGroup.invRev X := by
      have := congrArg FreeGroup.invRev h
      simpa [PathMap.letterImage, GraphMap.toPathMap, FreeGroup.invRev_invRev,
        FreeGroup.invRev_append] using this
    refine ⟨SubdivisionPoint.ofSplit h' (by simpa [FreeGroup.invRev] using hY)
      (by simpa [FreeGroup.invRev] using hX), ?_, ?_⟩
    · simp [SubdivisionPoint.cut, SubdivisionPoint.ofSplit, FreeGroup.invRev_invRev]
    · simp [SubdivisionPoint.cut, SubdivisionPoint.ofSplit]
  · have h' : f.emap e = X ++ Y := h
    refine ⟨SubdivisionPoint.ofSplit h' hX hY, ?_, ?_⟩
    · simp [SubdivisionPoint.cut, SubdivisionPoint.ofSplit]
    · simp [SubdivisionPoint.cut, SubdivisionPoint.ofSplit]

end GraphMap

lemma Subdivision.length_subLetter_of_eq {G : Graph} {e : G.E} {a : G.Letter} (ha : a.1 = e) :
    (subLetter e a).length = 2 := by
  unfold subLetter; split_ifs <;> simp

variable {G₀ : Graph} {φ : PathMap G₀ G₀} {hφ : φ.IsIrreducibleClass} {k : ℕ} {Λ : ℝ}

/-- When the Perron root exceeds one, the forward `Df`-orbit of any oriented edge reaches an oriented
edge whose image has at least two letters. -/
theorem IsCleanRep.exists_long {G : Graph} {f : GraphMap G} (h : IsCleanRep φ k G f)
    (h1 : 1 < h.perron hφ) (c : G.Letter) :
    ∃ i, 2 ≤ (f.toPathMap.letterImage (f.Df^[i] c)).length := by
  by_contra hall
  push Not at hall
  have hone : ∀ i, f.toPathMap.letterImage (f.Df^[i] c) = [f.Df^[i + 1] c] := fun i => by
    obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons (f.Df^[i] c)
    have := hall i
    rw [hl] at this ⊢
    rw [Function.iterate_succ_apply']
    cases l with
    | nil => rfl
    | cons x l => simp at this
  have := h.nonempty
  obtain ⟨v, -, -, hv, -, hAv, -⟩ := perronRoot_spec f.transitionMatrix (h.irreducible hφ)
  have h1' : 1 < perronRoot f.transitionMatrix (h.irreducible hφ) := h1
  set ρ := perronRoot f.transitionMatrix (h.irreducible hφ) with hρ
  have hrow : ∀ x, ∑ y, (f.transitionMatrix x y : ℝ) * v y = ρ * v x := fun x => by
    simpa [Matrix.mulVec, dotProduct] using congrFun hAv x
  have hstep : ∀ i, v (f.Df^[i + 1] c).1 = ρ * v (f.Df^[i] c).1 := fun i => by
    rw [← hrow]
    have hcount : ∀ y, f.transitionMatrix (f.Df^[i] c).1 y =
        if (f.Df^[i + 1] c).1 = y then 1 else 0 := fun y => by
      change (f.toPathMap.emap _).countP _ = _
      rw [← Fold.countP_letterImage, hone]
      simp [List.countP_cons]
      split_ifs with hh <;> simp [hh]
    simp only [hcount, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hpow : ∀ i, v (f.Df^[i] c).1 = ρ ^ i * v c.1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [hstep, ih, pow_succ]; ring
  obtain ⟨xm, -, hxm⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v xm / v c.1) h1'
  have h2 : v xm < ρ ^ n * v c.1 := by
    rwa [div_lt_iff₀ (hv c.1)] at hn
  have h3 := hxm (f.Df^[n] c).1 (Finset.mem_univ _)
  rw [hpow] at h3
  linarith

/-- **Lengthening.** In a chain configuration, any oriented edge `c` can be made good (it does not
end at `P`, or its image has at least two letters) by subdivisions along its forward orbit, unless
the Perron root can be lowered. -/
theorem lengthen (hk : 1 ≤ k) (m : ℕ) : ∀ (G : Graph) (f : GraphMap G) (P : G.V) (a b c : G.Letter),
    IsChain hφ k Λ f P a b → (∃ i ≤ m, 2 ≤ (f.toPathMap.letterImage (f.Df^[i] c)).length) →
    Goal hφ k Λ ∨ ∃ (G' : Graph) (f' : GraphMap G') (P' : G'.V) (σ : G.Letter → G'.Letter),
      IsChain hφ k Λ f' P' (σ a) (σ b) ∧ f.Transport P f' P' σ ∧ f'.Good P' (σ c) := by
  induction m with
  | zero =>
    rintro G f P a b c hc ⟨i, hi, hlong⟩
    obtain rfl : i = 0 := by omega
    exact Or.inr ⟨G, f, P, id, hc, GraphMap.transport_id P, Or.inr hlong⟩
  | succ m ih =>
    rintro G f P a b c hc ⟨i, hi, hlong⟩
    rcases i with _ | i
    · exact Or.inr ⟨G, f, P, id, hc, GraphMap.transport_id P, Or.inr hlong⟩
    set D := f.Df^[i + 1] c with hD
    obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons D
    have hl0 : l ≠ [] := by
      rintro rfl
      rw [hl] at hlong
      simp at hlong
    obtain ⟨p, -, -⟩ := f.exists_split D (X := [f.Df D]) (Y := l) hl (by simp) hl0
    rcases hc.subdivide hk p with hc₁ | hgoal
    · have hlong₁ : ∃ i' ≤ m, 2 ≤ ((f.subdivide p).toPathMap.letterImage
          ((f.subdivide p).Df^[i'] (dir D.1 c))).length := by
        refine ⟨i, by omega, ?_⟩
        rw [(f.transport_subdivide p P).iterate, GraphMap.letterImage_dir]
        obtain ⟨r, hr⟩ := p.cut_head (f.Df^[i] c)
        rw [hr, subPath_cons, List.length_append]
        have : f.Df (f.Df^[i] c) = D := by rw [hD, Function.iterate_succ_apply']
        rw [this, length_subLetter_of_eq rfl]
        omega
      rcases ih _ _ _ _ _ _ hc₁ hlong₁ with hgoal | ⟨G', f', P', σ, hc', htr, hgood⟩
      · exact Or.inl hgoal
      · exact Or.inr ⟨G', f', P', σ ∘ dir D.1, hc', (f.transport_subdivide p P).trans htr, hgood⟩
    · exact Or.inl hgoal

lemma Subdivision.dir_fst_ne_of_eq {G : Graph} {e : G.E} {a a' : G.Letter} (ha : a.1 = e)
    (ha' : a'.1 = e) (h : a ≠ a') : (dir e a).1 ≠ (dir e a').1 := by
  rcases a with ⟨x, s⟩
  rcases a' with ⟨y, t⟩
  simp only at ha ha'
  subst ha ha'
  cases s <;> cases t <;> simp_all [dir]

/-! ## One folding step -/

/-- The conclusion of a folding step for oriented edges `c, c'` with a common initial vertex: if they
do not start at `P`, the configuration is transported to one where `c, c'` are identified (or the
Perron root drops); if they start at `P`, the Perron root drops. -/
abbrev StepGoal (hφ : φ.IsIrreducibleClass) (k : ℕ) (Λ : ℝ) {G : Graph} (f : GraphMap G) (P : G.V)
    (a b c c' : G.Letter) : Prop :=
  (G.start c ≠ P → Goal hφ k Λ ∨ ∃ (G' : Graph) (f' : GraphMap G') (P' : G'.V)
      (σ : G.Letter → G'.Letter), IsChain hφ k Λ f' P' (σ a) (σ b) ∧ f.Transport P f' P' σ ∧
        σ c = σ c') ∧ (G.start c = P → Goal hφ k Λ)

lemma StepGoal.of_goal {G : Graph} {f : GraphMap G} {P : G.V} {a b c c' : G.Letter}
    (hg : Goal hφ k Λ) : StepGoal hφ k Λ f P a b c c' :=
  ⟨fun _ => Or.inl hg, fun _ => hg⟩

lemma StepGoal.symm {G : Graph} {f : GraphMap G} {P : G.V} {a b c c' : G.Letter}
    (hst : G.start c = G.start c') (h : StepGoal hφ k Λ f P a b c' c) :
    StepGoal hφ k Λ f P a b c c' := by
  refine ⟨fun hs => ?_, fun hs => h.2 (hst ▸ hs)⟩
  rcases h.1 (hst ▸ hs) with hg | ⟨G', f', P', σ, hc, htr, hσ⟩
  · exact Or.inl hg
  · exact Or.inr ⟨G', f', P', σ, hc, htr, hσ.symm⟩

lemma StepGoal.of_subdivide {G : Graph} {f : GraphMap G} {P : G.V} {a b c c' : G.Letter} {e : G.E}
    (p : f.SubdivisionPoint e)
    (h : StepGoal hφ k Λ (f.subdivide p) (some P) (dir e a) (dir e b) (dir e c) (dir e c')) :
    StepGoal hφ k Λ f P a b c c' := by
  refine ⟨fun hs => ?_, fun hs => h.2 (by rw [start_dir, hs])⟩
  have hs' : (G.subdivide e).start (dir e c) ≠ some P := by rw [start_dir]; simpa using hs
  rcases h.1 hs' with hg | ⟨G', f', P', σ, hc, htr, hσ⟩
  · exact Or.inl hg
  · exact Or.inr ⟨G', f', P', σ ∘ dir e, hc, (f.transport_subdivide p P).trans htr, hσ⟩

/-- A folding step when the image of `c'` has at least two letters. -/
theorem step_core (hk : 1 ≤ k) {G : Graph} {f : GraphMap G} {P : G.V} {a b : G.Letter}
    (hch : IsChain hφ k Λ f P a b) {c c' : G.Letter} (hcc : c ≠ c') (hst : G.start c = G.start c')
    {ℓ : G.Letter} {L L' : List G.Letter} (hc : f.toPathMap.letterImage c = ℓ :: L)
    (hc' : f.toPathMap.letterImage c' = ℓ :: L') (hL' : L' ≠ []) (hgc : f.Good P c) :
    StepGoal hφ k Λ f P a b c c' := by
  by_cases hL : L = []
  · -- `c` has a one-letter image: cut `c'` after its first letter and fold
    subst hL
    have hfin : G.finish c ≠ P := by
      rcases hgc with h | h
      · exact h
      · rw [hc] at h; simp at h
    have hne : c.1 ≠ c'.1 := by
      intro h12
      rcases Graph.eq_or_eq_flip h12.symm with h2 | h2
      · exact hcc h2.symm
      · rw [h2, PathMap.letterImage_flip, hc] at hc'
        have := congrArg List.length hc'
        simp [FreeGroup.invRev] at this
        exact hL' this
    obtain ⟨p, hp, -⟩ := f.exists_split c' (X := [ℓ]) (Y := L') hc' (by simp) hL'
    rcases hch.subdivide hk p with hch₁ | hg
    · apply StepGoal.of_subdivide p
      refine hch₁.fold hk (fun h => dir_fst_ne hne (congrArg Prod.fst h))
        (by rw [start_dir, start_dir, hst]) ?_ ?_ ?_
      · rw [GraphMap.letterImage_dir, GraphMap.letterImage_dir, hp]
        simp [GraphMap.SubdivisionPoint.cut, hne, hc]
      · rw [finish_dir_of_ne hne]; simpa using hfin
      · rw [finish_dir_of_eq rfl]; simp
    · exact StepGoal.of_goal hg
  · -- both images are long: cut `c` after its first letter, then `c'` after the same letter
    obtain ⟨p₁, hp₁, hp₁'⟩ := f.exists_split c (X := [ℓ]) (Y := L) hc (by simp) hL
    have hZ : ∃ Z, Z ≠ [] ∧ p₁.cut c' = ℓ :: Z := by
      by_cases h12 : c'.1 = c.1
      · rcases Graph.eq_or_eq_flip h12 with h2 | h2
        · exact absurd h2.symm hcc
        · rw [h2, hp₁']
          have hfl := f.toPathMap.letterImage_flip c
          rw [hc, ← h2, hc', Graph.invRev_cons] at hfl
          obtain ⟨x, Z, hxZ⟩ := List.exists_cons_of_ne_nil
            (show FreeGroup.invRev L ≠ [] by simpa [FreeGroup.invRev] using hL)
          rw [hxZ, List.cons_append] at hfl
          have hx : ℓ = x := (List.cons.inj hfl).1
          rw [← hx] at hxZ
          refine ⟨Z, ?_, hxZ⟩
          rintro rfl
          have hL1 : L = [(ℓ.1, !ℓ.2)] := by
            have := congrArg FreeGroup.invRev hxZ
            simpa [FreeGroup.invRev_invRev, FreeGroup.invRev] using this
          have hred := f.isReduced_letterImage c
          rw [hc, hL1] at hred
          simp at hred
      · exact ⟨L', hL', by simp [GraphMap.SubdivisionPoint.cut, h12, hc']⟩
    obtain ⟨Z, hZ, hcut⟩ := hZ
    rcases hch.subdivide hk p₁ with hch₁ | hg
    swap
    · exact StepGoal.of_goal hg
    apply StepGoal.of_subdivide p₁
    have himg₁ : (f.subdivide p₁).toPathMap.letterImage (dir c.1 c') =
        subPath c.1 [ℓ] ++ subPath c.1 Z := by
      rw [GraphMap.letterImage_dir, hcut, ← subPath_append]; rfl
    have himg₁c : (f.subdivide p₁).toPathMap.letterImage (dir c.1 c) = subPath c.1 [ℓ] := by
      rw [GraphMap.letterImage_dir, hp₁]
    have hne₁ : (dir c.1 c).1 ≠ (dir c.1 c').1 := by
      by_cases h12 : c.1 = c'.1
      · exact dir_fst_ne_of_eq rfl h12.symm hcc
      · exact dir_fst_ne h12
    obtain ⟨p₂, hp₂, -⟩ := (f.subdivide p₁).exists_split (dir c.1 c') himg₁
      (subPath_ne_nil (by simp)) (subPath_ne_nil hZ)
    rcases hch₁.subdivide hk p₂ with hch₂ | hg
    swap
    · exact StepGoal.of_goal hg
    apply StepGoal.of_subdivide p₂
    refine hch₂.fold hk (fun h => dir_fst_ne hne₁ (congrArg Prod.fst h))
      (by rw [start_dir, start_dir, start_dir, start_dir, hst]) ?_ ?_ ?_
    · rw [GraphMap.letterImage_dir, GraphMap.letterImage_dir, hp₂]
      have : p₂.cut (dir c.1 c) = (f.subdivide p₁).toPathMap.letterImage (dir c.1 c) := by
        simp [GraphMap.SubdivisionPoint.cut, hne₁]
      rw [this, himg₁c]
    · rw [finish_dir_of_ne hne₁, finish_dir_of_eq rfl]; simp
    · rw [finish_dir_of_eq rfl]; simp

/-- **One folding step.** Two distinct good oriented edges with a common initial vertex and the same
direction image can be identified (by subdividing and folding), or the Perron root drops. -/
theorem chain_step (hk : 1 ≤ k) {G : Graph} {f : GraphMap G} {P : G.V} {a b : G.Letter}
    (hch : IsChain hφ k Λ f P a b) {c c' : G.Letter} (hcc : c ≠ c') (hst : G.start c = G.start c')
    (hD : f.Df c = f.Df c') (hgc : f.Good P c) (hgc' : f.Good P c') :
    StepGoal hφ k Λ f P a b c c' := by
  obtain ⟨L, hL⟩ := f.letterImage_eq_Df_cons c
  obtain ⟨L', hL'⟩ := f.letterImage_eq_Df_cons c'
  rw [← hD] at hL'
  by_cases h' : L' = []
  · by_cases h : L = []
    · subst h h'
      have hfin : ∀ {x}, f.Good P x → f.toPathMap.letterImage x = [f.Df c] → G.finish x ≠ P :=
        fun {x} hx hxl => by
          rcases hx with hx | hx
          · exact hx
          · rw [hxl] at hx; simp at hx
      exact hch.fold hk hcc hst (by rw [hL, hL']) (hfin hgc hL) (hfin hgc' hL')
    · exact (step_core hk hch (Ne.symm hcc) hst.symm hL' hL h hgc').symm hst
  · exact step_core hk hch hcc hst hL hL' h' hgc

/-! ## The chain argument -/

/-- **The chain argument** (Bestvina–Handel, proof of Theorem 1.7). A chain configuration with
`Df^n a = Df^n b` and `Λ > 1` yields a clean representative with smaller Perron root. -/
theorem chain (hk : 1 ≤ k) (h1 : 1 < Λ) (n : ℕ) :
    ∀ (G : Graph) (f : GraphMap G) (P : G.V) (a b : G.Letter), IsChain hφ k Λ f P a b →
      f.Df^[n] a = f.Df^[n] b → Goal hφ k Λ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G f P a b hch heq
  rcases n with _ | m
  · obtain ⟨-, -, -, -, -, hab, -⟩ := hch
    exact (hab (congrArg Prod.fst heq)).elim
  by_cases hm : f.Df^[m] a = f.Df^[m] b
  · exact ih m (by omega) G f P a b hch hm
  -- lengthen `Df^m a`
  have hlong : ∀ {G : Graph} {f : GraphMap G} {P : G.V} {a b : G.Letter},
      IsChain hφ k Λ f P a b → ∀ c, ∃ i, 2 ≤ (f.toPathMap.letterImage (f.Df^[i] c)).length :=
    fun {_ _ _ _ _} hch c => by
      obtain ⟨h, hΛ, -⟩ := hch
      exact h.exists_long (hΛ ▸ h1) c
  obtain ⟨i, hi⟩ := hlong hch (f.Df^[m] a)
  rcases lengthen hk i G f P a b _ hch ⟨i, le_rfl, hi⟩ with hg | ⟨G₁, f₁, P₁, σ, hch₁, htr₁, hg₁⟩
  · exact hg
  -- lengthen `Df^m b`
  obtain ⟨i', hi'⟩ := hlong hch₁ (σ (f.Df^[m] b))
  rcases lengthen hk i' G₁ f₁ P₁ _ _ _ hch₁ ⟨i', le_rfl, hi'⟩ with hg | ⟨G₂, f₂, P₂, τ, hch₂, htr₂, hg₂⟩
  · exact hg
  have htr := htr₁.trans htr₂
  have hit : ∀ j x, f₂.Df^[j] (τ (σ x)) = τ (σ (f.Df^[j] x)) := htr.iterate
  have hga : f₂.Good P₂ (τ (σ (f.Df^[m] a))) := htr₂.2 _ hg₁
  by_cases hm₂ : τ (σ (f.Df^[m] a)) = τ (σ (f.Df^[m] b))
  · exact ih m (by omega) G₂ f₂ P₂ _ _ hch₂ (by rw [hit, hit, hm₂])
  have hst : G₂.start (τ (σ (f.Df^[m] a))) = G₂.start (τ (σ (f.Df^[m] b))) := by
    obtain ⟨-, -, -, ha, hb, -⟩ := hch₂
    rw [← hit, ← hit, GraphMap.start_Df_iterate, GraphMap.start_Df_iterate, ha, hb]
  have hD : f₂.Df (τ (σ (f.Df^[m] a))) = f₂.Df (τ (σ (f.Df^[m] b))) := by
    have hD1 : ∀ x, f₂.Df (τ (σ x)) = τ (σ (f.Df x)) := htr.1
    rw [hD1, hD1, ← Function.iterate_succ_apply' f.Df, ← Function.iterate_succ_apply' f.Df, heq]
  have hstep := chain_step hk hch₂ hm₂ hst hD hga hg₂
  by_cases hP : G₂.start (τ (σ (f.Df^[m] a))) = P₂
  · exact hstep.2 hP
  rcases hstep.1 hP with hg | ⟨G₃, f₃, P₃, π, hch₃, htr₃, hπ⟩
  · exact hg
  exact ih m (by omega) G₃ f₃ P₃ _ _ hch₃ (by rw [htr₃.iterate, htr₃.iterate, hit, hit, hπ])

end TrainTrack
