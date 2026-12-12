import BestvinaHandel.Fold
import BestvinaHandel.Subdivision

/-!
# Directions and their transport

The *direction map* `Df` of a graph map sends an oriented edge to the first oriented edge of its
image (Bestvina–Handel, p. 8). A turn `(a, b)` at a vertex is illegal when `Df^n a = Df^n b` for
some `n`. This file sets up the bookkeeping of the fold-chain argument in the proof of Theorem 1.7:

* a *chain configuration* (`IsChain`): a clean representative with Perron root `Λ` and a vertex `P`
  of valence two, with two distinct edges `a, b` at it, whose forward orbit never returns to `P`;
* *transports* (`Transport`) between such configurations, under which `Df` commutes with the map on
  oriented edges, and which keep the property `Good` (an oriented edge does not end at `P`, or its
  image has at least two letters);
* the transport of chain configurations under subdivision and folding: either the configuration
  survives (with the same Perron root) or there is a clean representative with smaller Perron root
  (`Goal`).

## Main definitions

* `GraphMap.Df`, `GraphMap.Good`, `GraphMap.Transport`, `IsChain`, `Goal`
* `Subdivision.dir`: oriented edges of `G` as oriented edges of `G.subdivide e` (their initial
  halves)
-/

namespace TrainTrack

open PathMap

namespace GraphMap

variable {G G' G'' : Graph} (f : GraphMap G)

/-- The direction map: the first letter of the image of an oriented edge. -/
def Df (a : G.Letter) : G.Letter := (f.toPathMap.letterImage a).headD a

lemma letterImage_eq_Df_cons (a : G.Letter) :
    ∃ l, f.toPathMap.letterImage a = f.Df a :: l := by
  obtain ⟨x, l, h⟩ := List.exists_cons_of_ne_nil (f.letterImage_ne_nil a)
  exact ⟨l, by rw [h]; simp [Df, h]⟩

lemma start_Df (a : G.Letter) : G.start (f.Df a) = f.vmap (G.start a) := by
  obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons a
  have := f.toPathMap.isPath_letterImage a
  rw [hl] at this
  exact this.1

lemma start_Df_iterate (j : ℕ) (a : G.Letter) :
    G.start (f.Df^[j] a) = f.vmap^[j] (G.start a) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, start_Df]

/-- An oriented edge is *good* (relative to the vertex `P`) when it does not end at `P` or its image
has at least two letters (so that it can be cut). -/
def Good (P : G.V) (x : G.Letter) : Prop :=
  G.finish x ≠ P ∨ 2 ≤ (f.toPathMap.letterImage x).length

/-- A transport of oriented edges from `(f, P)` to `(f', P')`: it commutes with the direction maps
and keeps good oriented edges good. -/
def Transport (P : G.V) (f' : GraphMap G') (P' : G'.V) (σ : G.Letter → G'.Letter) : Prop :=
  (∀ x, f'.Df (σ x) = σ (f.Df x)) ∧ ∀ x, f.Good P x → f'.Good P' (σ x)

variable {f}

lemma Transport.iterate {P : G.V} {f' : GraphMap G'} {P' : G'.V} {σ : G.Letter → G'.Letter}
    (h : f.Transport P f' P' σ) (j : ℕ) (x : G.Letter) : f'.Df^[j] (σ x) = σ (f.Df^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h.1, ih]

lemma Transport.trans {P : G.V} {f' : GraphMap G'} {P' : G'.V} {σ : G.Letter → G'.Letter}
    {f'' : GraphMap G''} {P'' : G''.V} {τ : G'.Letter → G''.Letter}
    (h : f.Transport P f' P' σ) (h' : f'.Transport P' f'' P'' τ) :
    f.Transport P f'' P'' (τ ∘ σ) :=
  ⟨fun x => by simp [h'.1, h.1], fun x hx => h'.2 _ (h.2 x hx)⟩

lemma transport_id (P : G.V) : f.Transport P f P id := ⟨fun _ => rfl, fun _ h => h⟩

end GraphMap

/-! ## Chain configurations -/

section Chain

variable {G₀ : Graph} {φ : PathMap G₀ G₀} (hφ : φ.IsIrreducibleClass) (k : ℕ) (Λ : ℝ)

/-- Some clean representative has Perron root smaller than `Λ`. -/
def Goal : Prop :=
  ∃ (G' : Graph) (f' : GraphMap G') (h' : IsCleanRep φ k G' f'), h'.perron hφ < Λ

/-- A chain configuration: `f` is a clean representative with Perron root `Λ`, and `P` is a vertex of
valence two, with oriented edges `a, b` on distinct edges starting at it, whose forward orbit never
returns to `P`. -/
def IsChain {G : Graph} (f : GraphMap G) (P : G.V) (a b : G.Letter) : Prop :=
  ∃ h : IsCleanRep φ k G f, h.perron hφ = Λ ∧ G.valence P = 2 ∧ G.start a = P ∧ G.start b = P ∧
    a.1 ≠ b.1 ∧ ∀ j, f.vmap^[j + 1] P ≠ P

end Chain

/-! ## Subdivision -/

namespace Subdivision

variable {G : Graph} (e : G.E)

/-- An oriented edge of `G` as an oriented edge of `G.subdivide e`: its initial half. -/
def dir (a : G.Letter) : (G.subdivide e).Letter :=
  if a.1 = e then (if a.2 then (some e, true) else (none, false)) else (some a.1, a.2)

variable {e}

lemma subLetter_eq_dir_cons (a : G.Letter) : ∃ l, subLetter e a = dir e a :: l := by
  unfold subLetter dir
  split_ifs <;> exact ⟨_, rfl⟩

lemma start_dir (a : G.Letter) : (G.subdivide e).start (dir e a) = some (G.start a) := by
  rcases a with ⟨x, b⟩
  unfold dir
  by_cases hx : x = e
  · subst hx; cases b <;> simp [Graph.start]
  · cases b <;> simp [Graph.start, hx]

lemma finish_dir_of_ne {a : G.Letter} (ha : a.1 ≠ e) :
    (G.subdivide e).finish (dir e a) = some (G.finish a) := by
  rcases a with ⟨x, b⟩
  simp only at ha
  cases b <;> simp [dir, Graph.finish, ha]

lemma finish_dir_of_eq {a : G.Letter} (ha : a.1 = e) : (G.subdivide e).finish (dir e a) = none := by
  rcases a with ⟨x, b⟩
  simp only at ha
  subst ha
  cases b <;> simp [dir, Graph.finish]

lemma dir_fst_ne {a b : G.Letter} (h : a.1 ≠ b.1) : (dir e a).1 ≠ (dir e b).1 := by
  rcases a with ⟨x, c⟩
  rcases b with ⟨y, d⟩
  simp only at h
  unfold dir
  by_cases hx : x = e <;> by_cases hy : y = e
  · exact absurd (hx.trans hy.symm) h
  · subst hx; cases c <;> simp [hy, h]
  · subst hy; cases d <;> simp [hx]
  · simp [hx, hy, h]

lemma subPath_invRev (l : List G.Letter) :
    subPath e (FreeGroup.invRev l) = FreeGroup.invRev (subPath e l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : FreeGroup.invRev (a :: l) = FreeGroup.invRev l ++ [(a.1, !a.2)] := by
      simp [FreeGroup.invRev]
    rw [this, subPath_append, ih]
    simp only [subPath_cons, subPath_nil, List.append_nil, FreeGroup.invRev_append, subLetter_flip]

lemma length_subPath_le (l : List G.Letter) : l.length ≤ (subPath e l).length := by
  induction l with
  | nil => simp [subPath_nil]
  | cons a l ih =>
    rw [subPath_cons, List.length_append, List.length_cons]
    have : 1 ≤ (subLetter e a).length := by
      obtain ⟨m, hm⟩ := subLetter_eq_dir_cons (e := e) a
      rw [hm]; simp
    omega

end Subdivision

namespace GraphMap

open Subdivision

variable {G : Graph} {f : GraphMap G} {e : G.E} (p : f.SubdivisionPoint e)

/-- The part of the image of an oriented edge `a` of `G` crossed by its initial half in
`G.subdivide e`. -/
def SubdivisionPoint.cut (a : G.Letter) : List G.Letter :=
  if a.1 = e then (if a.2 then p.α else FreeGroup.invRev p.β) else f.toPathMap.letterImage a

lemma letterImage_dir (a : G.Letter) :
    (f.subdivide p).toPathMap.letterImage (dir e a) = subPath e (p.cut a) := by
  rcases a with ⟨x, b⟩
  unfold dir SubdivisionPoint.cut
  by_cases hx : x = e
  · subst hx
    cases b
    · simp [PathMap.letterImage, GraphMap.toPathMap, subdivide_emap, SubdivisionPoint.word,
        subPath_invRev]
    · simp [PathMap.letterImage, GraphMap.toPathMap, subdivide_emap, SubdivisionPoint.word]
  · cases b
    · simp [hx, PathMap.letterImage, GraphMap.toPathMap, subdivide_emap, SubdivisionPoint.word,
        subPath_invRev]
    · simp [hx, PathMap.letterImage, GraphMap.toPathMap, subdivide_emap, SubdivisionPoint.word]

lemma SubdivisionPoint.cut_prefix (a : G.Letter) :
    ∃ Y, f.toPathMap.letterImage a = p.cut a ++ Y := by
  rcases a with ⟨x, b⟩
  unfold cut
  by_cases hx : x = e
  · subst hx
    cases b
    · refine ⟨FreeGroup.invRev p.α, ?_⟩
      simp [PathMap.letterImage, GraphMap.toPathMap, p.split, FreeGroup.invRev_append]
    · exact ⟨p.β, by simp [PathMap.letterImage, GraphMap.toPathMap, p.split]⟩
  · exact ⟨[], by simp [hx]⟩

lemma SubdivisionPoint.cut_ne_nil (a : G.Letter) : p.cut a ≠ [] := by
  rcases a with ⟨x, b⟩
  unfold cut
  by_cases hx : x = e
  · subst hx
    cases b
    · simpa [FreeGroup.invRev] using p.β_ne_nil
    · simpa using p.α_ne_nil
  · simpa [hx] using f.letterImage_ne_nil (x, b)

lemma Df_subdivide_dir (a : G.Letter) : (f.subdivide p).Df (dir e a) = dir e (f.Df a) := by
  obtain ⟨Y, hY⟩ := p.cut_prefix a
  obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons a
  obtain ⟨x, m, hxm⟩ := List.exists_cons_of_ne_nil (p.cut_ne_nil a)
  have hx : x = f.Df a := by
    rw [hl, hxm] at hY
    exact (List.cons.inj hY).1.symm
  obtain ⟨r, hr⟩ := subLetter_eq_dir_cons (e := e) x
  unfold Df
  rw [letterImage_dir, hxm, subPath_cons, hr, hx]
  rfl

lemma vmap_subdivide_iterate (j : ℕ) (v : G.V) :
    (f.subdivide p).vmap^[j] (some v) = some (f.vmap^[j] v) := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rfl

lemma good_subdivide_dir {P : G.V} {a : G.Letter} (h : f.Good P a) :
    (f.subdivide p).Good (some P) (dir e a) := by
  by_cases ha : a.1 = e
  · left
    rw [finish_dir_of_eq ha]
    simp
  · rcases h with h | h
    · left
      rw [finish_dir_of_ne ha]
      simpa using h
    · right
      rw [letterImage_dir]
      have : p.cut a = f.toPathMap.letterImage a := by simp [SubdivisionPoint.cut, ha]
      rw [this]
      exact h.trans (length_subPath_le _)

theorem transport_subdivide (P : G.V) : f.Transport P (f.subdivide p) (some P) (dir e) :=
  ⟨Df_subdivide_dir p, fun _ h => good_subdivide_dir p h⟩

end GraphMap

lemma Graph.connected_subdivide {G : Graph} (e : G.E) (hG : G.Connected) :
    (G.subdivide e).Connected := by
  have hsome : ∀ u w : G.V, ∃ l, (G.subdivide e).IsPath (some u) (some w) l := fun u w => by
    obtain ⟨l, hl⟩ := hG u w
    exact ⟨_, Subdivision.isPath_subPath (e := e) hl⟩
  have hnone : ∀ w : G.V, ∃ l, (G.subdivide e).IsPath none (some w) l := fun w => by
    obtain ⟨l, hl⟩ := hsome (G.tgt e) w
    exact ⟨(none, true) :: l, by simpa [Graph.start, Graph.finish] using hl⟩
  intro u w
  rcases u with _ | u <;> rcases w with _ | w
  · exact ⟨[], rfl⟩
  · exact hnone w
  · obtain ⟨l, hl⟩ := hnone u
    exact ⟨_, Graph.isPath_invRev hl⟩
  · exact hsome u w

lemma GraphMap.toPathMap_toGraphMap_self {G : Graph} (g : GraphMap G) (hne hred) :
    g.toPathMap.toGraphMap hne hred = g := rfl

section Chain

variable {G₀ : Graph} {φ : PathMap G₀ G₀} {hφ : φ.IsIrreducibleClass} {k : ℕ} {Λ : ℝ}

open Subdivision in
/-- A chain configuration survives subdivision (or the Perron root can be lowered). -/
theorem IsChain.subdivide (hk : 1 ≤ k) {G : Graph} {f : GraphMap G} {P : G.V} {a b : G.Letter}
    (hc : IsChain hφ k Λ f P a b) {e : G.E} (p : f.SubdivisionPoint e) :
    IsChain hφ k Λ (f.subdivide p) (some P) (dir e a) (dir e b) ∨ Goal hφ k Λ := by
  obtain ⟨h, hΛ, hP, ha, hb, hab, hper⟩ := hc
  have := h.nonempty
  have hirr := f.subdivide_irreducible p (h.irreducible hφ)
  have hpf : perronRoot (f.subdivide p).toPathMap.countMatrix hirr = Λ := by
    rw [← hΛ]
    exact f.subdivide_perronRoot p (h.irreducible hφ) hirr
  rcases clean_or_lt hφ hk (f.subdivide p).toPathMap
      ((GraphMap.graphToPathHomotopyEquiv _).mp (f.subdivide_isHomotopyEquiv p h.he))
      (h.sameClass.trans (f.subdivide_sameOuterClass p)) (Graph.connected_subdivide e h.connected)
      (by simp only [Fintype.card_option]; have := h.euler; omega) hirr (f.subdivide p).ne_nil
    with ⟨hred, h₁⟩ | ⟨G', f', h', hlt⟩
  · left
    refine ⟨h₁, ?_, ?_, ?_, ?_, dir_fst_ne hab, fun j => ?_⟩
    · rw [← hpf]; rfl
    · rw [Graph.valence_subdivide_some]; exact hP
    · rw [start_dir, ha]
    · rw [start_dir, hb]
    · change (f.subdivide p).vmap^[j + 1] (some P) ≠ some P
      rw [GraphMap.vmap_subdivide_iterate]
      simpa using hper j
  · exact Or.inr ⟨G', f', h', hpf ▸ hlt⟩

end Chain


/-! ## Folding -/

lemma PathMap.mapPath_invRev {G H : Graph} (g : PathMap G H) (l : List G.Letter) :
    g.mapPath (FreeGroup.invRev l) = FreeGroup.invRev (g.mapPath l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : FreeGroup.invRev (a :: l) = FreeGroup.invRev l ++ [(a.1, !a.2)] := by
      simp [FreeGroup.invRev]
    rw [this, mapPath_append, ih]
    simp only [mapPath_cons, mapPath_nil, List.append_nil, FreeGroup.invRev_append, letterImage_flip]

lemma PathMap.letterImage_comp {G H K : Graph} (g : PathMap H K) (f : PathMap G H) (a : G.Letter) :
    (g.comp f).letterImage a = g.mapPath (f.letterImage a) := by
  rcases a with ⟨x, b⟩
  cases b
  · simp [letterImage, comp, mapPath_invRev]
  · rfl

lemma Graph.finish_eq_start_flip {G : Graph} (a : G.Letter) : G.finish a = G.start (a.1, !a.2) := by
  rcases a with ⟨x, b⟩
  cases b <;> rfl

namespace Fold

variable {G : Graph} {d₁ d₂ : G.Letter} (hne : d₁.1 ≠ d₂.1) (hst : G.start d₁ = G.start d₂)
  (hfin : G.finish d₁ ≠ G.finish d₂)

/-- The oriented edge of the folded graph that an oriented edge of `G` goes to. -/
def foldLetter (a : G.Letter) : (G.fold d₁ d₂ hfin).Letter :=
  if h : a.1 = d₂.1 then (if a.2 = d₂.2 then (⟨d₁.1, hne⟩, d₁.2) else (⟨d₁.1, hne⟩, !d₁.2))
  else (⟨a.1, h⟩, a.2)

lemma foldLetter_of_ne {a : G.Letter} (ha : a.1 ≠ d₂.1) :
    foldLetter hne hfin a = (⟨a.1, ha⟩, a.2) := by simp [foldLetter, ha]

lemma foldLetter_d₂ : foldLetter hne hfin d₂ = (⟨d₁.1, hne⟩, d₁.2) := by simp [foldLetter]

lemma foldLetter_flip (a : G.Letter) :
    foldLetter hne hfin (a.1, !a.2) = ((foldLetter hne hfin a).1, !(foldLetter hne hfin a).2) := by
  unfold foldLetter
  by_cases ha : a.1 = d₂.1
  · rcases a with ⟨x, b⟩
    simp only at ha
    by_cases hb : b = d₂.2
    · subst hb; simp [ha]
    · have : (!b) = d₂.2 := by cases b <;> cases h : d₂.2 <;> simp_all
      simp [ha, hb, this]
  · simp [ha]

lemma slideMap_letterImage_d₂ : (Slide.slideMap hne hst).letterImage d₂ = [d₁, d₂] := by
  have h := Slide.slideMap_emap_d₂ hne hst
  rcases d₂ with ⟨x, b⟩
  cases b <;> simp_all [letterImage, FreeGroup.invRev]

lemma foldProj_letterImage (a : G.Letter) :
    (foldProj hne hst hfin).letterImage a = [foldLetter hne hfin a] := by
  rw [foldProj, letterImage_comp, Collapse.collapseMap_mapPath]
  by_cases ha : a.1 = d₂.1
  · by_cases hb : a.2 = d₂.2
    · have : a = d₂ := Prod.ext ha hb
      subst this
      rw [slideMap_letterImage_d₂, foldLetter_d₂]
      simp [Collapse.colPath, Collapse.colLetter, hne]
    · have : a = (d₂.1, !d₂.2) := Prod.ext ha (by cases h : a.2 <;> cases h' : d₂.2 <;> simp_all)
      subst this
      rw [letterImage_flip, slideMap_letterImage_d₂, foldLetter_flip, foldLetter_d₂]
      simp [Collapse.colPath, Collapse.colLetter, hne, FreeGroup.invRev]
  · rw [Slide.slideMap_letterImage_of_ne hne hst ha, foldLetter_of_ne hne hfin ha]
    simp [Collapse.colPath, Collapse.colLetter, ha]

lemma foldProj_mapPath (l : List G.Letter) :
    (foldProj hne hst hfin).mapPath l = l.map (foldLetter hne hfin) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [mapPath_cons, ih, foldProj_letterImage]; rfl

variable {f : PathMap G G} (hv : f.vmap (G.finish d₁) = f.vmap (G.finish d₂))

lemma foldMap_letterImage (x : (G.fold d₁ d₂ hfin).Letter) :
    (foldMap hne hst hfin f hv).letterImage x = (foldProj hne hst hfin).mapPath
      (f.letterImage (x.1.1, x.2)) := by
  rcases x with ⟨y, b⟩
  cases b
  · simp [letterImage, foldMap, mapPath_invRev]
  · rfl

lemma foldMap_letterImage_foldLetter (hf : f.letterImage d₁ = f.letterImage d₂) (a : G.Letter) :
    (foldMap hne hst hfin f hv).letterImage (foldLetter hne hfin a) =
      (f.letterImage a).map (foldLetter hne hfin) := by
  have key : f.letterImage ((foldLetter hne hfin a).1.1, (foldLetter hne hfin a).2) =
      f.letterImage a := by
    unfold foldLetter
    by_cases ha : a.1 = d₂.1
    · by_cases hb : a.2 = d₂.2
      · have : a = d₂ := Prod.ext ha hb
        subst this
        simpa using hf
      · have : a = (d₂.1, !d₂.2) :=
          Prod.ext ha (by cases h : a.2 <;> cases h' : d₂.2 <;> simp_all)
        subst this
        simp only [ha, dite_true, hb, ite_false]
        rw [letterImage_flip, letterImage_flip, hf]
    · simp [ha]
  rw [foldMap_letterImage, foldProj_mapPath, key]

lemma start_fold (x : (G.fold d₁ d₂ hfin).Letter) :
    (G.fold d₁ d₂ hfin).start x =
      Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) ((G.slide d₁ d₂).start (x.1.1, x.2)) := by
  rcases x with ⟨y, b⟩
  cases b <;> rfl

lemma collapseV_finish_d₁ :
    Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (G.finish d₁) = ⟨G.finish d₁, by
      rw [Slide.finish_d₂]; exact hfin⟩ := by
  simp [Graph.collapseV, Slide.finish_d₂, hfin]

include hst in
lemma start_foldLetter (a : G.Letter) :
    (G.fold d₁ d₂ hfin).start (foldLetter hne hfin a) =
      Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (G.start a) := by
  rw [start_fold]
  unfold foldLetter
  by_cases ha : a.1 = d₂.1
  · by_cases hb : a.2 = d₂.2
    · have : a = d₂ := Prod.ext ha hb
      subst this
      simp only [dite_true, ite_true]
      rw [Slide.start_of_ne hne, ← hst]
    · have : a = (d₂.1, !d₂.2) := Prod.ext ha (by cases h : a.2 <;> cases h' : d₂.2 <;> simp_all)
      subst this
      have h1 : (d₂.1, !d₂.2).2 ≠ d₂.2 := by simp
      simp only [ha, dite_true, h1, ite_false]
      rw [Slide.start_of_ne (a := (d₁.1, !d₁.2)) hne, ← Graph.finish_eq_start_flip,
        ← Graph.finish_eq_start_flip]
      apply Subtype.ext
      simp [Graph.collapseV, Slide.finish_d₂, Slide.start_d₂, hfin]
  · simp only [ha, dite_false]
    rw [Slide.start_of_ne ha]

include hst in
lemma finish_foldLetter (a : G.Letter) :
    (G.fold d₁ d₂ hfin).finish (foldLetter hne hfin a) =
      Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (G.finish a) := by
  rw [Graph.finish_eq_start_flip, Graph.finish_eq_start_flip, ← foldLetter_flip, start_foldLetter hne hst]

lemma collapseV_eq_iff {u v : G.V} (hv1 : v ≠ G.finish d₁) (hv2 : v ≠ G.finish d₂) :
    Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) u =
      Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) v ↔ u = v := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    by_cases hu : u = G.finish d₂
    · exfalso
      simp [Graph.collapseV, Slide.finish_d₂, Slide.start_d₂, hu, hv2] at h'
      exact hv1 h'.symm
    · simpa [Graph.collapseV, Slide.finish_d₂, hu, hv2] using h'
  · rintro rfl; rfl

lemma src_fold (x : (G.fold d₁ d₂ hfin).E) :
    (G.fold d₁ d₂ hfin).src x = Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (G.src x.1) := by
  have hx : x.1 ≠ d₂.1 := x.2
  show Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (if x.1 = d₂.1 ∧ d₂.2 = true then G.finish d₁ else G.src x.1) = _
  simp only [show ¬(x.1 = d₂.1 ∧ _) from fun h => hx h.1, ite_false]

lemma tgt_fold (x : (G.fold d₁ d₂ hfin).E) :
    (G.fold d₁ d₂ hfin).tgt x = Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (G.tgt x.1) := by
  have hx : x.1 ≠ d₂.1 := x.2
  show Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (if x.1 = d₂.1 ∧ d₂.2 = false then G.finish d₁ else G.tgt x.1) = _
  simp only [show ¬(x.1 = d₂.1 ∧ _) from fun h => hx h.1, ite_false]

/-- Valences in the folded graph: a vertex other than the two terminal vertices loses one edge if it
is the common initial vertex, and keeps its valence otherwise. -/
lemma valence_fold {v : G.V} (hv1 : v ≠ G.finish d₁) (hv2 : v ≠ G.finish d₂) :
    (G.fold d₁ d₂ hfin).valence (Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) v) +
      (if G.start d₂ = v then 1 else 0) = G.valence v := by
  have hsrc : (Finset.univ.filter fun x : (G.fold d₁ d₂ hfin).E => (G.fold d₁ d₂ hfin).src x =
      Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) v).card =
      ∑ x : {e : G.E // e ≠ d₂.1}, if G.src x.1 = v then 1 else 0 := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => by
      rw [src_fold]; exact if_congr (collapseV_eq_iff hfin hv1 hv2) rfl rfl
  have htgt : (Finset.univ.filter fun x : (G.fold d₁ d₂ hfin).E => (G.fold d₁ d₂ hfin).tgt x =
      Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) v).card =
      ∑ x : {e : G.E // e ≠ d₂.1}, if G.tgt x.1 = v then 1 else 0 := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => by
      rw [tgt_fold]; exact if_congr (collapseV_eq_iff hfin hv1 hv2) rfl rfl
  unfold Graph.valence
  rw [hsrc, htgt, Finset.card_filter, Finset.card_filter]
  have h1 := Fintype.sum_eq_add_sum_subtype_ne (fun e : G.E => if G.src e = v then 1 else 0) d₂.1
  have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun e : G.E => if G.tgt e = v then 1 else 0) d₂.1
  have hd : ((if G.src d₂.1 = v then 1 else 0) + (if G.tgt d₂.1 = v then 1 else 0) : ℕ) =
      if G.start d₂ = v then 1 else 0 := by
    rcases d₂ with ⟨y, b⟩
    cases b
    · have : G.src y ≠ v := fun h => hv2 (by simpa [Graph.finish] using h.symm)
      simp [Graph.start, this]
    · have : G.tgt y ≠ v := fun h => hv2 (by simpa [Graph.finish] using h.symm)
      simp [Graph.start, this]
  omega

lemma vmap_foldMap_iterate (j : ℕ) (x : (G.fold d₁ d₂ hfin).V) :
    (foldMap hne hst hfin f hv).vmap^[j + 1] x =
      Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (f.vmap^[j + 1] x.1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    conv_lhs => rw [Function.iterate_succ_apply', ih]
    show Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin)
      (f.vmap (Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) _).1) = _
    rw [vmap_collapseV hfin hv, ← Function.iterate_succ_apply' f.vmap]

end Fold


/-! ## Two lemmas on reduced paths -/

lemma isReduced_invRev {α : Type*} [DecidableEq α] {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) : FreeGroup.IsReduced (FreeGroup.invRev L) :=
  FreeGroup.IsReduced.of_reduce_eq (by rw [FreeGroup.reduce_invRev, h.reduce_eq])

/-- A nonempty reduced word is not its own inverse. -/
lemma invRev_ne_self {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (L : List (α × Bool)), L.length = n → FreeGroup.IsReduced L → L ≠ [] →
      FreeGroup.invRev L ≠ L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hL hne heq
  rcases L with _ | ⟨a, L⟩
  · exact hne rfl
  rcases L.eq_nil_or_concat with rfl | ⟨Z, c, rfl⟩
  · simp only [FreeGroup.invRev, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
    have := congrArg Prod.snd heq
    cases h : a.2 <;> simp_all
  · rw [List.concat_eq_append] at *
    have h1 : FreeGroup.invRev (a :: (Z ++ [c])) =
        (c.1, !c.2) :: (FreeGroup.invRev Z ++ [(a.1, !a.2)]) := by
      simp [FreeGroup.invRev]
    rw [h1, List.cons.injEq] at heq
    obtain ⟨hac, hZ⟩ := heq
    obtain ⟨hZ, hc⟩ := List.append_inj' hZ rfl
    simp only [List.cons.injEq, and_true] at hc
    have hZred : FreeGroup.IsReduced Z := by
      have := hL.infix (L₁ := Z) ⟨[a], [c], by simp⟩
      exact this
    rcases Z.eq_nil_or_concat with rfl | ⟨Z', z, rfl⟩
    · -- `a :: [c]` with `c = a⁻¹` is not reduced
      have : a.1 = c.1 → a.2 = c.2 := by simpa using hL
      rw [← hc] at this
      have h2 : a.2 = !a.2 := this rfl
      cases h : a.2 <;> simp [h] at h2
    · rw [List.concat_eq_append] at *
      exact ih (Z' ++ [z]).length (by simp at hn ⊢; omega) _ rfl hZred (by simp) hZ

/-- A homotopy equivalence does not send two distinct oriented edges with the same endpoints to the
same path. -/
lemma GraphMap.false_of_same_ends {G : Graph} (f : GraphMap G) (hf : f.IsHomotopyEquiv)
    {x y : G.Letter} (hxy : x ≠ y) (hs : G.start x = G.start y) (hfi : G.finish x = G.finish y)
    (himg : f.toPathMap.letterImage x = f.toPathMap.letterImage y) : False := by
  have hpath : G.IsPath (G.finish x) (G.finish x) [(x.1, !x.2), y] := by
    have hfx : G.finish (x.1, !x.2) = G.start x := by
      rw [Graph.finish_eq_start_flip]; simp
    refine ⟨by rw [← Graph.finish_eq_start_flip], by rw [hfx, hs], hfi.symm⟩
  have hred : FreeGroup.IsReduced [(x.1, !x.2), y] := by
    refine FreeGroup.isReduced_cons_cons.mpr ⟨fun h1 => ?_, FreeGroup.IsReduced.singleton⟩
    simp only at h1 ⊢
    have : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
    cases hx : x.2 <;> cases hy : y.2 <;> simp_all
  have himg' : f.mapPath [(x.1, !x.2), y] =
      FreeGroup.invRev (f.toPathMap.letterImage x) ++ f.toPathMap.letterImage x := by
    rw [← GraphMap.toPathMap_mapPath, PathMap.mapPath_cons, PathMap.mapPath_cons,
      PathMap.mapPath_nil, List.append_nil, letterImage_flip, himg]
  have := (hf _ _).injOn ⟨hpath, hred⟩ (show [] ∈ {l | G.IsPath (G.finish x) (G.finish x) l ∧
    FreeGroup.IsReduced l} from ⟨rfl, FreeGroup.IsReduced.nil⟩)
    (show FreeGroup.reduce (f.mapPath _) = FreeGroup.reduce (f.mapPath []) by
      rw [himg', FreeGroup.reduce_invRev_left_cancel]; rfl)
  simp at this

lemma GraphMap.isReduced_letterImage {G : Graph} (f : GraphMap G) (a : G.Letter) :
    FreeGroup.IsReduced (f.toPathMap.letterImage a) := by
  unfold PathMap.letterImage
  split_ifs
  · exact f.isReduced a.1
  · exact isReduced_invRev (f.isReduced a.1)

/-- An oriented edge on the same edge as `d` is `d` or its reverse. -/
lemma Graph.eq_or_eq_flip {G : Graph} {a d : G.Letter} (h : a.1 = d.1) : a = d ∨ a = (d.1, !d.2) := by
  rcases a with ⟨x, b⟩
  rcases d with ⟨y, c⟩
  simp only at h
  subst h
  cases b <;> cases c <;> simp

/-! ## Chain configurations under folding -/

section ChainFold

variable {G₀ : Graph} {φ : PathMap G₀ G₀} {hφ : φ.IsIrreducibleClass} {k : ℕ} {Λ : ℝ}

/-- Folding two oriented edges `d₁ ≠ d₂` with a common initial vertex and the same image, neither of
which ends at `P`. If they do not start at `P`, the chain configuration survives (transported by
`Fold.foldLetter`, which identifies `d₁` and `d₂`), or the Perron root can be lowered. If they start
at `P`, the Perron root can be lowered (the fold leaves `P` with valence one). -/
theorem IsChain.fold (hk : 1 ≤ k) {G : Graph} {f : GraphMap G} {P : G.V} {a b : G.Letter}
    (hc : IsChain hφ k Λ f P a b) {d₁ d₂ : G.Letter} (hd : d₁ ≠ d₂) (hst : G.start d₁ = G.start d₂)
    (hf : f.toPathMap.letterImage d₁ = f.toPathMap.letterImage d₂) (hP1 : G.finish d₁ ≠ P)
    (hP2 : G.finish d₂ ≠ P) :
    (G.start d₁ ≠ P → Goal hφ k Λ ∨ ∃ (G' : Graph) (f' : GraphMap G') (P' : G'.V)
        (σ : G.Letter → G'.Letter), IsChain hφ k Λ f' P' (σ a) (σ b) ∧ f.Transport P f' P' σ ∧
          σ d₁ = σ d₂) ∧
      (G.start d₁ = P → Goal hφ k Λ) := by
  obtain ⟨h, hΛ, hval, ha, hb, hab, hper⟩ := hc
  have hfin : G.finish d₁ ≠ G.finish d₂ := fun hfi =>
    f.false_of_same_ends ((f.graphToPathHomotopyEquiv).mpr
      ((f.graphToPathHomotopyEquiv).mp h.he)) hd hst hfi hf
  have hne : d₁.1 ≠ d₂.1 := by
    intro h12
    rcases Graph.eq_or_eq_flip h12.symm with h2 | h2
    · exact hd h2.symm
    · rw [h2, letterImage_flip] at hf
      exact invRev_ne_self _ _ rfl (f.isReduced_letterImage d₁) (f.letterImage_ne_nil d₁) hf.symm
  have hPc : ∀ {v : G.V}, v ≠ G.finish d₁ → v ≠ G.finish d₂ →
      v ≠ (G.slide d₁ d₂).finish d₂ := fun _ h2 => by rw [Slide.finish_d₂]; exact h2
  rcases fold_clean_or_lt hφ hk h hne hst hfin hf with ⟨hred, h₁, hpf⟩ | ⟨G', f', h', hlt⟩
  · have hv := Fold.valence_fold hfin (v := P) (Ne.symm hP1) (Ne.symm hP2)
    refine ⟨fun hsP => Or.inr ?_, fun hsP => ?_⟩
    · -- the configuration survives
      set g := (Fold.foldMap hne hst hfin f.toPathMap (f.vmap_finish_eq hf)).toGraphMap
        (Fold.foldMap_emap_ne_nil hne hst hfin f.ne_nil _) hred with hg
      have hnd : ∀ {x : G.Letter}, G.start x = P → x.1 ≠ d₂.1 := fun {x} hx hx2 => by
        rcases Graph.eq_or_eq_flip hx2 with rfl | rfl
        · exact hsP (hst.trans hx)
        · exact hP2 (by rw [Graph.finish_eq_start_flip]; exact hx)
      have himg : ∀ x : G.Letter, g.toPathMap.letterImage (Fold.foldLetter hne hfin x) =
          (f.toPathMap.letterImage x).map (Fold.foldLetter hne hfin) :=
        Fold.foldMap_letterImage_foldLetter hne hst hfin (f.vmap_finish_eq hf) hf
      have hcol : ∀ {v : G.V}, Graph.collapseV (G := G.slide d₁ d₂) d₂ (Fold.slide_hd hfin) v =
          Graph.collapseV (G := G.slide d₁ d₂) d₂ (Fold.slide_hd hfin) P ↔ v = P :=
        Fold.collapseV_eq_iff hfin (Ne.symm hP1) (Ne.symm hP2)
      refine ⟨_, g, Graph.collapseV (G := G.slide d₁ d₂) d₂ (Fold.slide_hd hfin) P,
        Fold.foldLetter hne hfin, ⟨h₁, hpf.trans hΛ, ?_, ?_, ?_, ?_, ?_⟩, ⟨fun x => ?_, fun x hx => ?_⟩,
        ?_⟩
      · have : G.start d₂ ≠ P := fun h' => hsP (hst.trans h')
        simpa [this, hval] using hv
      · rw [Fold.start_foldLetter hne hst, ha]
      · rw [Fold.start_foldLetter hne hst, hb]
      · rw [Fold.foldLetter_of_ne hne hfin (hnd ha), Fold.foldLetter_of_ne hne hfin (hnd hb)]
        exact fun h' => hab (congrArg Subtype.val h')
      · intro j
        have hP : (Graph.collapseV (G := G.slide d₁ d₂) d₂ (Fold.slide_hd hfin) P).1 = P := by
          simp [Graph.collapseV, Slide.finish_d₂, Ne.symm hP2]
        change (Fold.foldMap hne hst hfin f.toPathMap (f.vmap_finish_eq hf)).vmap^[j + 1] _ ≠ _
        rw [Fold.vmap_foldMap_iterate, hP]
        exact fun h' => hper j (hcol.mp h')
      · obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons x
        unfold GraphMap.Df
        rw [himg, hl]
        rfl
      · rcases hx with hx | hx
        · left
          rw [Fold.finish_foldLetter hne hst]
          exact fun h' => hx (hcol.mp h')
        · right
          rw [himg, List.length_map]
          exact hx
      · rw [Fold.foldLetter_of_ne hne hfin hne, Fold.foldLetter_d₂]
    · -- the fold leaves `P` with valence one
      exfalso
      have : G.start d₂ = P := hst.symm.trans hsP
      simp only [this, ite_true] at hv
      rw [hval] at hv
      exact h₁.noValenceOne (Graph.collapseV (G := G.slide d₁ d₂) d₂ (Fold.slide_hd hfin) P)
        (by omega)
  · have hlt' : h'.perron hφ < Λ := hΛ ▸ hlt
    exact ⟨fun _ => Or.inl ⟨G', f', h', hlt'⟩, fun _ => ⟨G', f', h', hlt'⟩⟩

end ChainFold

end TrainTrack
