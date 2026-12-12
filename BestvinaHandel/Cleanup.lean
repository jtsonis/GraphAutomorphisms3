import BestvinaHandel.Collapse

/-!
# Cleaning up a representative

After a fold, a topological representative may need tightening, and the result may have edges
with trivial image (a pretrivial forest), valence-one vertices, or invariant forests. Bestvina and
Handel remove these by tightening, collapsing pretrivial forests, valence-one homotopies and
collapsing maximal invariant forests (pp. 12–15). Here all of these are collapses of single edges
(`Collapse.lean`) interleaved with tightening.

`cleanup` performs them all and records how the transition matrix changes: the result is bounded
by a principal submatrix of the transition matrix of the input, strictly unless nothing needed to
be done (the input was reduced, without valence-one vertices and without invariant
forests). With `perronRoot_lt_of_le_submatrix` this gives Lemmas 1.11 and 1.15 of
Bestvina–Handel.

## Main definitions

* `PathMap.toGraphMap`: a `PathMap` with nonempty reduced edge images as a `GraphMap`
* `IsCleanRep φ k G f`: `f : G → G` is a topological representative of `φ` on a connected graph
  with `|E| = |V| + k`, without valence-one vertices and without invariant forests

## Main results

* `IsCleanRep.irreducible`: clean representatives of an irreducible class are irreducible
* `cleanup`
-/

namespace TrainTrack

open PathMap

namespace PathMap

variable {G : Graph}

/-- A `PathMap` whose edge images are nonempty and reduced, as a `GraphMap`. -/
def toGraphMap (f : PathMap G G) (hne : ∀ e, f.emap e ≠ [])
    (hred : ∀ e, FreeGroup.IsReduced (f.emap e)) : GraphMap G where
  vmap := f.vmap
  emap := f.emap
  isPath := f.isPath
  ne_nil := hne
  isReduced := hred

@[simp] lemma toPathMap_toGraphMap (f : PathMap G G) (hne : ∀ e, f.emap e ≠ [])
    (hred : ∀ e, FreeGroup.IsReduced (f.emap e)) : (f.toGraphMap hne hred).toPathMap = f := rfl

lemma isReduced_tighten (f : PathMap G G) (e : G.E) : FreeGroup.IsReduced (f.tighten.emap e) :=
  FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem

lemma sublist_tighten (f : PathMap G G) (e : G.E) : List.Sublist (f.tighten.emap e) (f.emap e) :=
  FreeGroup.Red.sublist FreeGroup.reduce.red

lemma countMatrix_tighten_le (f : PathMap G G) (x y : G.E) :
    f.tighten.countMatrix x y ≤ f.countMatrix x y :=
  (sublist_tighten f x).countP_le

lemma sum_countP_eq_length {E : Type*} [Fintype E] [DecidableEq E] (l : List (E × Bool)) :
    ∑ y, l.countP (fun a => a.1 = y) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih, decide_eq_true_eq,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, List.length_cons]

/-- Tightening a non-reduced edge image strictly decreases some entry of its row. -/
lemma exists_countMatrix_tighten_lt (f : PathMap G G) {e : G.E}
    (h : ¬ FreeGroup.IsReduced (f.emap e)) : ∃ y, f.tighten.countMatrix e y < f.countMatrix e y := by
  by_contra hall
  push Not at hall
  have hs := sublist_tighten f e
  have hlen : (f.tighten.emap e).length < (f.emap e).length :=
    lt_of_le_of_ne hs.length_le fun heq =>
      h (by rw [← hs.eq_of_length heq]; exact isReduced_tighten f e)
  have : (f.emap e).length ≤ (f.tighten.emap e).length := by
    rw [← sum_countP_eq_length, ← sum_countP_eq_length]
    exact Finset.sum_le_sum fun y _ => hall y
  omega

lemma isInvariantSet_tighten {f : PathMap G G} {F : Set G.E} (h : f.IsInvariantSet F) :
    f.tighten.IsInvariantSet F :=
  fun e he a ha => h e he a ((sublist_tighten f e).subset ha)

/-- A homotopy equivalence sends no loop to the trivial path. -/
lemma src_ne_tgt_of_emap_eq_nil {f : PathMap G G} (hf : f.IsHomotopyEquiv) {e : G.E}
    (he : f.emap e = []) : G.src e ≠ G.tgt e := by
  intro h
  obtain ⟨g, hgf, -⟩ := hf
  have h1 : G.IsPath (G.src e) (G.src e) [(e, true)] := by simp [Graph.start, Graph.finish, h]
  have := faithful_of_homotopic_id hgf h1 (l₂ := []) rfl (by simp [mapPath, letterImage, he])
  have h2 := FreeGroup_eq_nil_of_mk_eq_one (l := [(e, true)]) (by simp [FreeGroup.IsReduced])
    (by rw [this]; rfl)
  simp at h2

end PathMap

namespace Graph

variable {G : Graph}

lemma noCycleIn_empty : G.NoCycleIn ∅ := by
  intro v l _ _ hne
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hne
  exact ⟨a, ha, Set.notMem_empty _⟩

/-- An edge of a set spanning no cycle is not a loop. -/
lemma src_ne_tgt_of_noCycleIn {F : Set G.E} (hF : G.NoCycleIn F) {c : G.E} (hc : c ∈ F) :
    G.src c ≠ G.tgt c := by
  intro h
  obtain ⟨a, ha, haF⟩ := hF (G.src c) [(c, true)] (by simp [Graph.start, Graph.finish, h])
    (by simp [FreeGroup.IsReduced]) (by simp)
  simp only [List.mem_singleton] at ha
  rw [ha] at haF
  exact haF hc

/-- At a valence-one vertex `v` ends a single edge, which is not a loop. -/
lemma exists_of_valence_eq_one {v : G.V} (h : G.valence v = 1) :
    ∃ d : G.Letter, G.start d ≠ G.finish d ∧ G.finish d = v ∧
      ∀ x : G.E, x ≠ d.1 → G.src x ≠ v ∧ G.tgt x ≠ v := by
  unfold valence at h
  rcases Nat.add_eq_one_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h2
    have hcv : G.tgt c = v := by
      have : c ∈ Finset.univ.filter fun e => G.tgt e = v := hc ▸ Finset.mem_singleton_self c
      exact (Finset.mem_filter.mp this).2
    have hsc : G.src c ≠ v := h1 (Finset.mem_univ c)
    refine ⟨(c, true), by simpa [Graph.start, Graph.finish, hcv] using hsc, by
      simpa [Graph.finish] using hcv, fun x hx => ⟨h1 (Finset.mem_univ x), fun htx => hx ?_⟩⟩
    have : x ∈ Finset.univ.filter fun e => G.tgt e = v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx⟩
    rw [hc] at this
    simpa using this
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hcv : G.src c = v := by
      have : c ∈ Finset.univ.filter fun e => G.src e = v := hc ▸ Finset.mem_singleton_self c
      exact (Finset.mem_filter.mp this).2
    have htc : G.tgt c ≠ v := h2 (Finset.mem_univ c)
    refine ⟨(c, false), by simpa [Graph.start, Graph.finish, hcv] using htc, by
      simpa [Graph.finish] using hcv, fun x hx => ⟨fun hsx => hx ?_, h2 (Finset.mem_univ x)⟩⟩
    have : x ∈ Finset.univ.filter fun e => G.src e = v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsx⟩
    rw [hc] at this
    simpa using this

end Graph

variable {G₀ : Graph} (φ : PathMap G₀ G₀)

/-- A clean topological representative of `φ`: a homotopy equivalence `f : G → G` in the outer
class of `φ`, on a connected graph with `|E| = |V| + k`, with no valence-one vertices and no
invariant forests. -/
structure IsCleanRep (k : ℕ) (G : Graph) (f : GraphMap G) : Prop where
  nonempty : Nonempty G.E
  he : f.IsHomotopyEquiv
  sameClass : SameOuterClass φ f.toPathMap
  connected : G.Connected
  euler : Fintype.card G.V + k = Fintype.card G.E
  noValenceOne : ∀ v, G.valence v ≠ 1
  noInvariantForest : ∀ S, G.IsForest S → ¬ f.IsInvariant S

variable {φ}

/-- Clean representatives of an irreducible class have irreducible transition matrices. -/
theorem IsCleanRep.irreducible (hφ : φ.IsIrreducibleClass) {k : ℕ} {G : Graph} {f : GraphMap G}
    (h : IsCleanRep φ k G f) : (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible :=
  haveI := h.nonempty
  hφ G f h.he h.sameClass h.noValenceOne h.noInvariantForest

lemma countMatrix_eq_zero_of_invariant {G : Graph} {f : PathMap G G} {F : Set G.E}
    (h : f.IsInvariantSet F) {c y : G.E} (hc : c ∈ F) (hy : y ∉ F) : f.countMatrix c y = 0 :=
  List.countP_eq_zero.mpr fun a ha hay => hy (by simpa using (of_decide_eq_true hay) ▸ h c hc a ha)

/-- **Cleanup.** From a representative `f : G → G` of `φ` (given by edge paths) on a connected graph
with `|E| = |V| + k`, together with an `f`-invariant edge set `F` spanning no cycle, tightening and
collapsing edges (pretrivial edges, valence-one edges, the edges of `F` and of invariant forests)
produce a clean representative `f'`, with an injection `ι` of its edges into those of `G` missing
`F`, whose transition matrix is bounded by the principal submatrix of that of `f` on `ι`; the bound
is strict, or `ι` is not surjective, unless `f` was already reduced, without valence-one vertices
and `F = ∅`. -/
theorem cleanup (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : ∀ (G : Graph) (f : PathMap G G) (F : Set G.E),
    Fintype.card G.E = n → f.IsHomotopyEquiv → SameOuterClass φ f → G.Connected →
    Fintype.card G.V + k = Fintype.card G.E → G.NoCycleIn F → f.IsInvariantSet F →
    ∃ (G' : Graph) (f' : GraphMap G') (ι : G'.E → G.E), IsCleanRep φ k G' f' ∧
      Function.Injective ι ∧ (∀ x, ι x ∉ F) ∧
      (∀ x y, f'.transitionMatrix x y ≤ f.countMatrix (ι x) (ι y)) ∧
      ((F = ∅ ∧ (∀ e, FreeGroup.IsReduced (f.emap e)) ∧ ∀ v, G.valence v ≠ 1) ∨
        ¬ Function.Surjective ι ∨ ∃ x y, f'.transitionMatrix x y < f.countMatrix (ι x) (ι y)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G f F hn hf hc hG heul hF hinv
  -- tighten
  set f₁ := f.tighten with hf₁def
  have hf₁ : f₁.IsHomotopyEquiv := IsHomotopyEquiv.of_homotopic hf (homotopic_tighten f)
  have hc₁ : SameOuterClass φ f₁ := hc.trans (SameOuterClass.of_homotopic (homotopic_tighten f))
  have hred₁ : ∀ e, FreeGroup.IsReduced (f₁.emap e) := isReduced_tighten f
  have hinv₁ : f₁.IsInvariantSet F := isInvariantSet_tighten hinv
  have hle₁ : ∀ x y, f₁.countMatrix x y ≤ f.countMatrix x y := countMatrix_tighten_le f
  -- collapsing an edge and applying the induction hypothesis
  have step : ∀ (d : G.Letter) (hd : G.start d ≠ G.finish d) (Fnew : Set G.E), F ⊆ Fnew →
      (G.collapse d hd).NoCycleIn (Subtype.val ⁻¹' Fnew) →
      (Collapse.conj hd f₁).IsInvariantSet (Subtype.val ⁻¹' Fnew) →
      (∀ x y : (G.collapse d hd).E, y.1 ∉ Fnew →
        (Collapse.conj hd f₁).countMatrix x y ≤ f₁.countMatrix x.1 y.1) →
      ∃ (G' : Graph) (f' : GraphMap G') (ι : G'.E → G.E), IsCleanRep φ k G' f' ∧
        Function.Injective ι ∧ (∀ x, ι x ∉ F) ∧
        (∀ x y, f'.transitionMatrix x y ≤ f.countMatrix (ι x) (ι y)) ∧
        ((F = ∅ ∧ (∀ e, FreeGroup.IsReduced (f.emap e)) ∧ ∀ v, G.valence v ≠ 1) ∨
          ¬ Function.Surjective ι ∨ ∃ x y, f'.transitionMatrix x y < f.countMatrix (ι x) (ι y)) := by
    intro d hd Fnew hFF hnc hinv' hcount
    have hcard := Collapse.card_E hd
    have hVcard := Collapse.card_V hd
    obtain ⟨G', f', ι', hclean, hinj, hnot, hle, -⟩ := ih (Fintype.card (G.collapse d hd).E)
      (by omega) (G.collapse d hd) (Collapse.conj hd f₁) (Subtype.val ⁻¹' Fnew) rfl
      (Collapse.conj_isHomotopyEquiv hd hf₁) (hc₁.trans (Collapse.conj_sameOuterClass hd f₁))
      (Collapse.connected hd hG) (by omega) hnc hinv'
    refine ⟨G', f', Subtype.val ∘ ι', hclean, Subtype.val_injective.comp hinj, fun x hx =>
      hnot x (hFF hx), fun x y => ?_, Or.inr (Or.inl fun hs => ?_)⟩
    · exact (hle x y).trans ((hcount _ _ (hnot y)).trans (hle₁ _ _))
    · obtain ⟨x, hx⟩ := hs d.1
      exact (ι' x).2 hx
  -- case analysis
  by_cases hFne : F.Nonempty
  · -- collapse an edge of `F`
    obtain ⟨c, hcF⟩ := hFne
    have hd : G.start (c, true) ≠ G.finish (c, true) := by
      simpa [Graph.start, Graph.finish] using G.src_ne_tgt_of_noCycleIn hF hcF
    refine step (c, true) hd F subset_rfl (Collapse.noCycleIn hd hF hcF)
      (Collapse.isInvariantSet hd hinv₁ hcF) fun x y hy => ?_
    rw [Collapse.countMatrix_conj, countMatrix_eq_zero_of_invariant hinv₁ hcF hy]
    simp
  have hF0 : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFne
  subst hF0
  have hnc0 : ∀ {H : Graph}, H.NoCycleIn (∅ : Set H.E) := Graph.noCycleIn_empty
  by_cases hnil : ∃ e, f₁.emap e = []
  · -- collapse a pretrivial edge
    obtain ⟨e, he⟩ := hnil
    have hd : G.start (e, true) ≠ G.finish (e, true) := by
      simpa [Graph.start, Graph.finish] using src_ne_tgt_of_emap_eq_nil hf₁ he
    refine step (e, true) hd ∅ subset_rfl (by simpa using hnc0) (by simp [IsInvariantSet])
      fun x y _ => ?_
    rw [Collapse.countMatrix_conj]
    have : f₁.countMatrix e y.1 = 0 := by simp [countMatrix, he]
    simp [this]
  push Not at hnil
  by_cases hval : ∃ v, G.valence v = 1
  · -- valence-one homotopy
    obtain ⟨v, hv⟩ := hval
    obtain ⟨d, hd, hdv, hother⟩ := Graph.exists_of_valence_eq_one hv
    refine step d hd ∅ subset_rfl (by simpa using hnc0) (by simp [IsInvariantSet])
      fun x y _ => ?_
    rw [Collapse.countMatrix_conj]
    have := hother x.1 x.2
    simp [hdv, this.1, this.2]
  push Not at hval
  set g := f₁.toGraphMap hnil hred₁
  by_cases hforest : ∃ S, G.IsForest S ∧ g.IsInvariant S
  · -- collapse an edge of an invariant forest
    obtain ⟨S, ⟨⟨c, hcS⟩, hSnc⟩, hSinv⟩ := hforest
    have hd : G.start (c, true) ≠ G.finish (c, true) := by
      simpa [Graph.start, Graph.finish] using G.src_ne_tgt_of_noCycleIn hSnc hcS
    refine step (c, true) hd S (Set.empty_subset _) (Collapse.noCycleIn hd hSnc hcS)
      (Collapse.isInvariantSet hd hSinv hcS) fun x y hy => ?_
    rw [Collapse.countMatrix_conj,
      countMatrix_eq_zero_of_invariant (show f₁.IsInvariantSet S from hSinv) hcS hy]
    simp
  push Not at hforest
  -- `f₁` is clean
  have hne : Nonempty G.E := Fintype.card_pos_iff.mp (by omega)
  refine ⟨G, g, id, ⟨hne, (g.graphToPathHomotopyEquiv).mpr hf₁, hc₁, hG, heul, hval,
    fun S hS hSi => hforest S hS hSi⟩, Function.injective_id, fun x hx => hx, hle₁, ?_⟩
  by_cases hred : ∀ e, FreeGroup.IsReduced (f.emap e)
  · exact Or.inl ⟨rfl, hred, hval⟩
  · push Not at hred
    obtain ⟨e, he⟩ := hred
    obtain ⟨y, hy⟩ := exists_countMatrix_tighten_lt f he
    exact Or.inr (Or.inr ⟨e, y, hy⟩)

end TrainTrack
