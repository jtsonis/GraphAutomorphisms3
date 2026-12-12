import BestvinaHandel.Descent

/-!
# Folding two edges

Let `d₁, d₂` be oriented edges of `G` on distinct edges with a common initial vertex and distinct
terminal vertices. The elementary fold of `d₁` and `d₂` (Bestvina–Handel, p. 14) identifies them.
We build it in two steps, each a homotopy equivalence:

* the *slide* `G.slide d₁ d₂`: the initial end of `d₂` is slid along `d₁` to the terminal vertex of
  `d₁` (same vertices and edges, `d₂ ↦ d₁ d₂`);
* the collapse of (the slid) `d₂`, which merges `finish d₂` into `finish d₁`.

If a self-map `f` sends `d₁` and `d₂` to the same path, the induced self-map of the folded graph is
`π ∘ f` on edges, where `π` sends `d₂` to `d₁`. Its transition matrix is obtained from that of `f` by
lumping the (equal) rows of `d₁` and `d₂`, so it is irreducible with the same Perron root
(Bestvina–Handel, Lemma 1.15). If it is not clean, a cleanup strictly lowers the Perron root.

## Main definitions

* `Graph.slide`, `Slide.slideMap`, `Slide.unslideMap`
* `Graph.fold`, `Fold.foldProj`: the folded graph and the fold `G → G.fold d₁ d₂`
* `Fold.foldMap`: the induced self-map of the folded graph
* `lumpMatrix` (in `PerronFrobenius/Irreducible.lean`) describes its transition matrix

## Main results

* `Slide.isHomotopyEquiv_slideMap`
* `Fold.foldMap_sameOuterClass`, `Fold.countMatrix_foldMap`
* `clean_or_lt`: a homotopy equivalence of the right class with an irreducible transition matrix
  is clean, or a cleanup strictly lowers the Perron root
* `fold_clean_or_lt`: folding a clean representative (Bestvina–Handel, Lemma 1.15)
-/

namespace TrainTrack

open PathMap

namespace Graph

variable (G : Graph)

/-- Slide the initial end of the oriented edge `d₂` along `d₁`: the result has the same vertices and
edges, and `d₂` now starts at the terminal vertex of `d₁`. -/
abbrev slide (d₁ d₂ : G.Letter) : Graph where
  V := G.V
  E := G.E
  src e := if e = d₂.1 ∧ d₂.2 = true then G.finish d₁ else G.src e
  tgt e := if e = d₂.1 ∧ d₂.2 = false then G.finish d₁ else G.tgt e

end Graph

lemma mk_mul_flip {E : Type*} [DecidableEq E] (a : E × Bool) :
    FreeGroup.mk [a] * FreeGroup.mk [(a.1, !a.2)] = 1 := by
  have : FreeGroup.mk [(a.1, !a.2)] = (FreeGroup.mk [a])⁻¹ := by
    rw [FreeGroup.inv_mk]; simp [FreeGroup.invRev]
  rw [this, mul_inv_cancel]

lemma mk_cons_cancel {E : Type*} [DecidableEq E] (a : E × Bool) (l : List (E × Bool)) :
    FreeGroup.mk (a :: (a.1, !a.2) :: l) = FreeGroup.mk l :=
  Quot.sound FreeGroup.Red.Step.cons_not

lemma mk_append_cancel {E : Type*} [DecidableEq E] (l : List (E × Bool)) (a : E × Bool) :
    FreeGroup.mk (l ++ [a, (a.1, !a.2)]) = FreeGroup.mk l := by
  have : FreeGroup.Red.Step (l ++ a :: (a.1, !a.2) :: []) (l ++ []) := FreeGroup.Red.Step.not
  have h : FreeGroup.mk (l ++ a :: (a.1, !a.2) :: []) = FreeGroup.mk (l ++ []) := Quot.sound this
  simpa using h

namespace Slide

variable {G : Graph} {d₁ d₂ : G.Letter}

lemma start_of_ne {a : G.Letter} (ha : a.1 ≠ d₂.1) : (G.slide d₁ d₂).start a = G.start a := by
  rcases a with ⟨x, b⟩
  cases b <;> simp [Graph.start, ha]

lemma finish_of_ne {a : G.Letter} (ha : a.1 ≠ d₂.1) : (G.slide d₁ d₂).finish a = G.finish a := by
  rcases a with ⟨x, b⟩
  cases b <;> simp [Graph.finish, ha]

lemma start_d₂ : (G.slide d₁ d₂).start d₂ = G.finish d₁ := by
  rcases d₂ with ⟨x, b⟩
  cases b <;> simp [Graph.start]

lemma finish_d₂ : (G.slide d₁ d₂).finish d₂ = G.finish d₂ := by
  rcases d₂ with ⟨x, b⟩
  cases b <;> simp [Graph.finish]

variable (hne : d₁.1 ≠ d₂.1) (hst : G.start d₁ = G.start d₂)
include hne hst

/-- The slide `G → G.slide d₁ d₂`: `d₂ ↦ d₁ d₂`. -/
def slideMap : PathMap G (G.slide d₁ d₂) where
  vmap v := v
  emap e := if e = d₂.1 then (if d₂.2 then [d₁, (e, true)] else [(e, true), (d₁.1, !d₁.2)])
    else [(e, true)]
  isPath e := by
    rcases d₂ with ⟨x, b⟩
    rcases d₁ with ⟨y, c⟩
    simp only [ne_eq] at hne
    by_cases he : e = x
    · subst he
      have hne' : y ≠ e := hne
      cases b <;> cases c <;>
        simp_all [Graph.start, Graph.finish]
    · cases b <;> simp [Graph.start, Graph.finish, he]

lemma isPath_unslide (e : G.E) :
    G.IsPath ((G.slide d₁ d₂).src e) ((G.slide d₁ d₂).tgt e)
      (if e = d₂.1 then (if d₂.2 then [(d₁.1, !d₁.2), (e, true)] else [(e, true), d₁])
        else [(e, true)]) := by
  rcases d₂ with ⟨x, b⟩
  rcases d₁ with ⟨y, c⟩
  simp only [ne_eq] at hne
  by_cases he : e = x
  · subst he
    have hne' : y ≠ e := hne
    cases b <;> cases c <;>
      simp_all [Graph.start, Graph.finish]
  · cases b <;> simp [Graph.start, Graph.finish, he]

/-- The inverse slide `G.slide d₁ d₂ → G`: `d₂ ↦ d₁⁻¹ d₂`. -/
def unslideMap : PathMap (G.slide d₁ d₂) G where
  vmap v := v
  emap e := if e = d₂.1 then (if d₂.2 then [(d₁.1, !d₁.2), (e, true)] else [(e, true), d₁])
    else [(e, true)]
  isPath e := isPath_unslide hne hst e

lemma slideMap_letterImage_of_ne {a : G.Letter} (ha : a.1 ≠ d₂.1) :
    (slideMap hne hst).letterImage a = [a] := by
  rcases a with ⟨x, b⟩
  cases b <;> simp [slideMap, letterImage, ha, FreeGroup.invRev]

lemma unslideMap_letterImage_of_ne {a : G.Letter} (ha : a.1 ≠ d₂.1) :
    (unslideMap hne hst).letterImage a = [a] := by
  rcases a with ⟨x, b⟩
  cases b <;> simp [unslideMap, letterImage, ha, FreeGroup.invRev]

lemma slideMap_emap_of_ne {e : G.E} (he : e ≠ d₂.1) : (slideMap hne hst).emap e = [(e, true)] := by
  simp [slideMap, he]

lemma unslideMap_emap_of_ne {e : G.E} (he : e ≠ d₂.1) :
    (unslideMap hne hst).emap e = [(e, true)] := by
  simp [unslideMap, he]

lemma slideMap_emap_d₂ : (slideMap hne hst).emap d₂.1 =
    if d₂.2 then [d₁, (d₂.1, true)] else [(d₂.1, true), (d₁.1, !d₁.2)] := by
  simp [slideMap]

lemma unslideMap_emap_d₂ : (unslideMap hne hst).emap d₂.1 =
    if d₂.2 then [(d₁.1, !d₁.2), (d₂.1, true)] else [(d₂.1, true), d₁] := by
  simp [unslideMap]

theorem homotopic_unslide_slide :
    Homotopic ((unslideMap hne hst).comp (slideMap hne hst)) (PathMap.id G) := by
  refine homotopic_of_mk_eq (fun v => rfl) fun e => ?_
  change FreeGroup.mk ((unslideMap hne hst).mapPath ((slideMap hne hst).emap e)) =
    FreeGroup.mk [(e, true)]
  by_cases he : e = d₂.1
  · subst he
    rw [slideMap_emap_d₂]
    have h1 := unslideMap_letterImage_of_ne hne hst (a := d₁) hne
    have h2 := unslideMap_letterImage_of_ne hne hst (a := (d₁.1, !d₁.2)) hne
    cases h : d₂.2
    · have h3 : (unslideMap hne hst).letterImage (d₂.1, true) = [(d₂.1, true), d₁] := by
        simp [letterImage, unslideMap_emap_d₂, h]
      simp only [Bool.false_eq_true, ite_false, mapPath_cons, mapPath_nil, h2, h3,
        List.append_nil, List.cons_append, List.nil_append]
      exact mk_append_cancel [(d₂.1, true)] d₁
    · have h3 : (unslideMap hne hst).letterImage (d₂.1, true) = [(d₁.1, !d₁.2), (d₂.1, true)] := by
        simp [letterImage, unslideMap_emap_d₂, h]
      simp only [ite_true, mapPath_cons, mapPath_nil, h1, h3, List.append_nil, List.cons_append,
        List.nil_append]
      exact mk_cons_cancel d₁ _
  · rw [slideMap_emap_of_ne hne hst he]
    have := unslideMap_letterImage_of_ne hne hst (a := (e, true)) he
    simp [mapPath, this]

theorem homotopic_slide_unslide :
    Homotopic ((slideMap hne hst).comp (unslideMap hne hst)) (PathMap.id (G.slide d₁ d₂)) := by
  refine homotopic_of_mk_eq (fun v => rfl) fun e => ?_
  change FreeGroup.mk ((slideMap hne hst).mapPath ((unslideMap hne hst).emap e)) =
    FreeGroup.mk [(e, true)]
  by_cases he : e = d₂.1
  · subst he
    rw [unslideMap_emap_d₂]
    have h1 := slideMap_letterImage_of_ne hne hst (a := d₁) hne
    have h2 := slideMap_letterImage_of_ne hne hst (a := (d₁.1, !d₁.2)) hne
    cases h : d₂.2
    · have h3 : (slideMap hne hst).letterImage (d₂.1, true) = [(d₂.1, true), (d₁.1, !d₁.2)] := by
        simp [letterImage, slideMap_emap_d₂, h]
      simp only [Bool.false_eq_true, ite_false, mapPath_cons, mapPath_nil, h1, h3,
        List.append_nil, List.cons_append, List.nil_append]
      have := mk_append_cancel [(d₂.1, true)] (d₁.1, !d₁.2)
      simpa using this
    · have h3 : (slideMap hne hst).letterImage (d₂.1, true) = [d₁, (d₂.1, true)] := by
        simp [letterImage, slideMap_emap_d₂, h]
      simp only [ite_true, mapPath_cons, mapPath_nil, h2, h3, List.append_nil, List.cons_append,
        List.nil_append]
      have := mk_cons_cancel (d₁.1, !d₁.2) [(d₂.1, true)]
      simpa using this
  · rw [unslideMap_emap_of_ne hne hst he]
    have := slideMap_letterImage_of_ne hne hst (a := (e, true)) he
    simp [mapPath, this]

theorem isHomotopyEquiv_slideMap : (slideMap hne hst).IsHomotopyEquiv :=
  ⟨unslideMap hne hst, homotopic_unslide_slide hne hst, homotopic_slide_unslide hne hst⟩

end Slide

namespace Fold

variable {G : Graph} {d₁ d₂ : G.Letter}

lemma slide_hd (hfin : G.finish d₁ ≠ G.finish d₂) :
    (G.slide d₁ d₂).start d₂ ≠ (G.slide d₁ d₂).finish d₂ := by
  rw [Slide.start_d₂, Slide.finish_d₂]; exact hfin

end Fold

/-- The graph obtained by folding `d₁` and `d₂`: slide `d₂` along `d₁`, then collapse it. -/
abbrev Graph.fold (G : Graph) (d₁ d₂ : G.Letter) (hfin : G.finish d₁ ≠ G.finish d₂) : Graph :=
  (G.slide d₁ d₂).collapse d₂ (Fold.slide_hd hfin)

namespace Fold

variable {G : Graph} {d₁ d₂ : G.Letter} (hne : d₁.1 ≠ d₂.1) (hst : G.start d₁ = G.start d₂)
  (hfin : G.finish d₁ ≠ G.finish d₂)

/-- The fold `G → G.fold d₁ d₂`. -/
def foldProj : PathMap G (G.fold d₁ d₂ hfin) :=
  (Collapse.collapseMap (slide_hd hfin)).comp (Slide.slideMap hne hst)

lemma vmap_collapseV {f : PathMap G G} (hv : f.vmap (G.finish d₁) = f.vmap (G.finish d₂))
    (u : G.V) : f.vmap (Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) u).1 = f.vmap u := by
  unfold Graph.collapseV
  split_ifs with h
  · simp only
    rw [Slide.start_d₂, hv, h, Slide.finish_d₂]
  · rfl

/-- The self-map of the folded graph induced by a self-map `f` of `G` identifying `d₁` and `d₂`:
each edge goes to the fold of its `f`-image. -/
def foldMap (f : PathMap G G) (hv : f.vmap (G.finish d₁) = f.vmap (G.finish d₂)) :
    PathMap (G.fold d₁ d₂ hfin) (G.fold d₁ d₂ hfin) where
  vmap v := Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) (f.vmap v.1)
  emap x := (foldProj hne hst hfin).mapPath (f.emap x.1)
  isPath x := by
    have h := (foldProj hne hst hfin).isPath_mapPath (f.isPath x.1)
    have hx : x.1 ≠ d₂.1 := x.2
    have hs : (G.slide d₁ d₂).src x.1 = G.src x.1 := by simp [hx]
    have ht : (G.slide d₁ d₂).tgt x.1 = G.tgt x.1 := by simp [hx]
    show (G.fold d₁ d₂ hfin).IsPath
      (Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin)
        (f.vmap (Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) ((G.slide d₁ d₂).src x.1)).1))
      (Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin)
        (f.vmap (Graph.collapseV (G := G.slide d₁ d₂) d₂ (slide_hd hfin) ((G.slide d₁ d₂).tgt x.1)).1)) _
    rw [hs, ht, vmap_collapseV hfin hv, vmap_collapseV hfin hv]
    exact h

/-- `f` conjugated by the slide. -/
def slideConj (f : PathMap G G) : PathMap (G.slide d₁ d₂) (G.slide d₁ d₂) :=
  ((Slide.slideMap hne hst).comp f).comp (Slide.unslideMap hne hst)

lemma unslideMap_letterImage_d₂ :
    (Slide.unslideMap hne hst).letterImage d₂ = [(d₁.1, !d₁.2), d₂] := by
  have h := Slide.unslideMap_emap_d₂ hne hst
  rcases d₂ with ⟨x, b⟩
  cases b <;> simp_all [letterImage, FreeGroup.invRev]

lemma _root_.TrainTrack.PathMap.letterImage_flip {H : Graph} (f : PathMap G H) (a : G.Letter) :
    f.letterImage (a.1, !a.2) = FreeGroup.invRev (f.letterImage a) := by
  rcases a with ⟨x, b⟩
  cases b <;> simp [letterImage, FreeGroup.invRev_invRev]

lemma freeHom_unslide_d₂ {f : PathMap G G} (hf : f.letterImage d₁ = f.letterImage d₂) :
    f.freeHom ((Slide.unslideMap hne hst).freeHom (FreeGroup.mk [d₂])) = 1 := by
  rw [freeHom_mk_letter, unslideMap_letterImage_d₂,
    show ([(d₁.1, !d₁.2), d₂] : List G.Letter) = [(d₁.1, !d₁.2)] ++ [d₂] from rfl,
    ← FreeGroup.mul_mk, map_mul, freeHom_mk_letter, freeHom_mk_letter, letterImage_flip, hf,
    ← FreeGroup.inv_mk, inv_mul_cancel]

theorem homotopic_conj_foldMap (f : PathMap G G) (hv : f.vmap (G.finish d₁) = f.vmap (G.finish d₂))
    (hf : f.letterImage d₁ = f.letterImage d₂) :
    Homotopic (Collapse.conj (slide_hd hfin) (slideConj hne hst f)) (foldMap hne hst hfin f hv) := by
  refine homotopic_of_mk_eq (fun v => rfl) fun x => ?_
  rw [Collapse.conj_emap, mk_mapPath]
  change _ = FreeGroup.mk ((foldProj hne hst hfin).mapPath (f.emap x.1))
  rw [mk_mapPath, foldProj, slideConj, freeHom_comp, freeHom_comp, freeHom_comp, freeHom_comp]
  simp only [MonoidHom.comp_apply]
  congr 2
  have hx : x.1 ≠ d₂.1 := x.2
  have hB : f.freeHom ((Slide.unslideMap hne hst).freeHom (FreeGroup.mk [(x.1, true)])) =
      FreeGroup.mk (f.emap x.1) := by
    rw [freeHom_mk_letter, Slide.unslideMap_letterImage_of_ne hne hst (a := (x.1, true)) hx,
      freeHom_mk_letter]
    rfl
  have hA := freeHom_unslide_d₂ hne hst hf
  have hC : f.freeHom ((Slide.unslideMap hne hst).freeHom (FreeGroup.mk [(d₂.1, !d₂.2)])) = 1 := by
    have : FreeGroup.mk [(d₂.1, !d₂.2)] = (FreeGroup.mk [d₂])⁻¹ := by
      rw [FreeGroup.inv_mk]; simp [FreeGroup.invRev]
    rw [this, map_inv, map_inv, hA, inv_one]
  unfold Collapse.liftEdge
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, map_mul, map_mul, hB]
  split_ifs <;> simp [hA, hC, ← FreeGroup.one_eq_mk]

theorem foldMap_sameOuterClass (f : PathMap G G)
    (hv : f.vmap (G.finish d₁) = f.vmap (G.finish d₂)) (hf : f.letterImage d₁ = f.letterImage d₂) :
    SameOuterClass f (foldMap hne hst hfin f hv) :=
  (SameOuterClass.conj (Slide.homotopic_unslide_slide hne hst)
    (Slide.homotopic_slide_unslide hne hst)).trans
    ((Collapse.conj_sameOuterClass (slide_hd hfin) _).trans
      (SameOuterClass.of_homotopic (homotopic_conj_foldMap hne hst hfin f hv hf)))

theorem foldMap_isHomotopyEquiv {f : PathMap G G} (hf₀ : f.IsHomotopyEquiv)
    (hv : f.vmap (G.finish d₁) = f.vmap (G.finish d₂)) (hf : f.letterImage d₁ = f.letterImage d₂) :
    (foldMap hne hst hfin f hv).IsHomotopyEquiv :=
  (foldMap_sameOuterClass hne hst hfin f hv hf).isHomotopyEquiv hf₀

/-- The edge of the folded graph that an edge of `G` goes to (`d₂ ↦ d₁`). -/
def foldEdge (z : G.E) : (G.fold d₁ d₂ hfin).E := if h : z = d₂.1 then ⟨d₁.1, hne⟩ else ⟨z, h⟩

lemma foldEdge_val (x : (G.fold d₁ d₂ hfin).E) : foldEdge hne hfin x.1 = x := by
  simp [foldEdge, x.2]

lemma foldEdge_d₂ : foldEdge hne hfin d₂.1 = ⟨d₁.1, hne⟩ := by simp [foldEdge]

lemma countP_foldProj_emap (z : G.E) (y : (G.fold d₁ d₂ hfin).E) :
    ((foldProj hne hst hfin).emap z).countP (fun a => a.1 = y) =
      if foldEdge hne hfin z = y then 1 else 0 := by
  change ((Collapse.collapseMap (slide_hd hfin)).mapPath ((Slide.slideMap hne hst).emap z)).countP
    _ = _
  rw [Collapse.collapseMap_mapPath, Collapse.countP_colPath]
  have hy : y.1 ≠ d₂.1 := y.2
  by_cases hz : z = d₂.1
  · subst hz
    rw [Slide.slideMap_emap_d₂, foldEdge_d₂]
    have h1 : (⟨d₁.1, hne⟩ : (G.fold d₁ d₂ hfin).E) = y ↔ d₁.1 = y.1 := Subtype.ext_iff
    split_ifs <;> simp_all [Ne.symm hy]
  · rw [Slide.slideMap_emap_of_ne hne hst hz]
    have h1 : foldEdge hne hfin z = y ↔ z = y.1 := by
      simp only [foldEdge, hz, dite_false]; exact Subtype.ext_iff
    by_cases h : z = y.1 <;> simp [h, h1, foldEdge_val]

lemma sum_map_ite_eq {E κ : Type*} [Fintype E] [DecidableEq E] [DecidableEq κ] (π : E → κ)
    (y : κ) (l : List (E × Bool)) :
    (l.map fun a => if π a.1 = y then 1 else 0).sum =
      ∑ z ∈ Finset.univ.filter (fun z => π z = y), l.countP (fun a => a.1 = z) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have h : ∀ z, (a :: l).countP (fun b => b.1 = z) =
        l.countP (fun b => b.1 = z) + if a.1 = z then 1 else 0 := fun z => by
      simp [List.countP_cons]
    simp only [h, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_ite_eq]
    simp

/-- The transition matrix of the folded map lumps the rows of `d₁` and `d₂`. -/
theorem countMatrix_foldMap (f : PathMap G G) (hv : f.vmap (G.finish d₁) = f.vmap (G.finish d₂)) :
    (foldMap hne hst hfin f hv).countMatrix =
      lumpMatrix f.countMatrix (foldEdge hne hfin) Subtype.val := by
  funext x y
  change ((foldProj hne hst hfin).mapPath (f.emap x.1)).countP _ = _
  rw [countP_mapPath]
  simp only [countP_foldProj_emap]
  exact sum_map_ite_eq _ y _

lemma countP_letterImage {H : Graph} (f : PathMap G H) (a : G.Letter) (y : H.E) :
    (f.letterImage a).countP (fun b => b.1 = y) = (f.emap a.1).countP (fun b => b.1 = y) := by
  unfold letterImage
  split_ifs
  · rfl
  · exact countP_invRev _ _

lemma countMatrix_row (f : PathMap G G) (hf : f.letterImage d₁ = f.letterImage d₂) (i : G.E) :
    f.countMatrix i = f.countMatrix (foldEdge hne hfin i).1 := by
  by_cases hi : i = d₂.1
  · subst hi
    funext y
    rw [foldEdge_d₂]
    simp only [countMatrix]
    rw [← countP_letterImage, ← countP_letterImage, hf]
  · simp [foldEdge, hi]

include hne hst in
theorem connected (hG : G.Connected) : (G.fold d₁ d₂ hfin).Connected := by
  refine Collapse.connected _ fun u w => ?_
  obtain ⟨l, hl⟩ := hG u w
  exact ⟨_, (Slide.slideMap hne hst).isPath_mapPath hl⟩

theorem card_E : Fintype.card (G.fold d₁ d₂ hfin).E + 1 = Fintype.card G.E :=
  Collapse.card_E (slide_hd hfin)

theorem card_V : Fintype.card (G.fold d₁ d₂ hfin).V + 1 = Fintype.card G.V :=
  Collapse.card_V (slide_hd hfin)

lemma foldProj_emap_ne_nil (z : G.E) : (foldProj hne hst hfin).emap z ≠ [] := by
  intro h
  have := countP_foldProj_emap hne hst hfin z (foldEdge hne hfin z)
  simp [h] at this

lemma foldMap_emap_ne_nil {f : PathMap G G} (hf : ∀ e, f.emap e ≠ [])
    (hv : f.vmap (G.finish d₁) = f.vmap (G.finish d₂)) (x : (G.fold d₁ d₂ hfin).E) :
    (foldMap hne hst hfin f hv).emap x ≠ [] := by
  change (foldProj hne hst hfin).mapPath (f.emap x.1) ≠ []
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hf x.1)
  rw [hal, mapPath_cons]
  intro h
  have h1 := (List.append_eq_nil_iff.mp h).1
  revert h1
  unfold letterImage
  split_ifs
  · exact foldProj_emap_ne_nil hne hst hfin a.1
  · simpa [FreeGroup.invRev] using foldProj_emap_ne_nil hne hst hfin a.1

end Fold

lemma Graph.isPath_finish_unique {G : Graph} {u u' w w' : G.V} {l : List G.Letter}
    (h : G.IsPath u w l) (h' : G.IsPath u' w' l) (hl : l ≠ []) : w = w' := by
  induction l generalizing u u' with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · exact h.2.symm.trans h'.2
    · exact ih h.2 h'.2 (List.cons_ne_nil _ _)

variable {G₀ : Graph} {φ : PathMap G₀ G₀}

/-- **Cleaning up strictly lowers the Perron root.** A homotopy equivalence in the class of `φ`
with an irreducible transition matrix is either already a clean representative, or a cleanup gives
a clean representative with strictly smaller Perron root. -/
theorem clean_or_lt (hφ : φ.IsIrreducibleClass) {k : ℕ} (hk : 1 ≤ k) {G : Graph} [Nonempty G.E]
    (g : PathMap G G) (hg : g.IsHomotopyEquiv) (hc : SameOuterClass φ g) (hG : G.Connected)
    (heul : Fintype.card G.V + k = Fintype.card G.E)
    (hirr : (g.countMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible) (hne : ∀ e, g.emap e ≠ []) :
    (∃ hred : ∀ e, FreeGroup.IsReduced (g.emap e), IsCleanRep φ k G (g.toGraphMap hne hred)) ∨
      ∃ (G' : Graph) (f' : GraphMap G') (h' : IsCleanRep φ k G' f'),
        h'.perron hφ < perronRoot g.countMatrix hirr := by
  by_cases hgood : (∀ e, FreeGroup.IsReduced (g.emap e)) ∧ (∀ v, G.valence v ≠ 1) ∧
      ∀ S, G.IsForest S → ¬ g.IsInvariantSet S
  · exact Or.inl ⟨hgood.1, ⟨inferInstance, (GraphMap.graphToPathHomotopyEquiv _).mpr hg, hc, hG,
      heul, hgood.2.1, fun S hS hinv => hgood.2.2 S hS hinv⟩⟩
  right
  by_cases hS : ∃ S, G.IsForest S ∧ g.IsInvariantSet S
  · obtain ⟨S, hS, hinv⟩ := hS
    obtain ⟨G', f', ι, h', hinj, hnotin, hle, -⟩ :=
      cleanup (φ := φ) k hk _ G g S rfl hg hc hG heul hS.2 hinv
    have hns : ¬ Function.Surjective ι := fun hsurj => by
      obtain ⟨e, he⟩ := hS.1
      obtain ⟨x, hx⟩ := hsurj e
      exact hnotin x (hx ▸ he)
    have := h'.nonempty
    exact ⟨G', f', h', perronRoot_lt_of_le_submatrix hirr (h'.irreducible hφ) ι hinj hle
      (Or.inr hns)⟩
  · obtain ⟨G', f', ι, h', hinj, -, hle, hdis⟩ :=
      cleanup (φ := φ) k hk _ G g ∅ rfl hg hc hG heul Graph.noCycleIn_empty
        (by simp [IsInvariantSet])
    have := h'.nonempty
    refine ⟨G', f', h', perronRoot_lt_of_le_submatrix hirr (h'.irreducible hφ) ι hinj hle ?_⟩
    rcases hdis with ⟨-, hred, hval⟩ | hns | hlt
    · exact absurd ⟨hred, hval, fun S' hS' hinv' => hS ⟨S', hS', hinv'⟩⟩ hgood
    · exact Or.inr hns
    · exact Or.inl hlt


lemma GraphMap.letterImage_ne_nil {G : Graph} (f : GraphMap G) (a : G.Letter) :
    f.toPathMap.letterImage a ≠ [] := by
  unfold PathMap.letterImage
  split_ifs
  · exact f.ne_nil a.1
  · intro h
    exact f.ne_nil a.1 (by simpa [FreeGroup.invRev, GraphMap.toPathMap] using h)

lemma GraphMap.vmap_finish_eq {G : Graph} (f : GraphMap G) {d₁ d₂ : G.Letter}
    (hf : f.toPathMap.letterImage d₁ = f.toPathMap.letterImage d₂) :
    f.toPathMap.vmap (G.finish d₁) = f.toPathMap.vmap (G.finish d₂) :=
  Graph.isPath_finish_unique (f.toPathMap.isPath_letterImage d₁)
    (hf ▸ f.toPathMap.isPath_letterImage d₂) (f.letterImage_ne_nil d₁)

/-- **Folding a clean representative** (Bestvina–Handel, Lemma 1.15). If `f` sends two oriented edges
`d₁, d₂` on distinct edges, with a common initial vertex and distinct terminal vertices, to the same
path, then either the folded map is a clean representative with the same Perron root, or there is a
clean representative with strictly smaller Perron root. -/
theorem fold_clean_or_lt (hφ : φ.IsIrreducibleClass) {k : ℕ} (hk : 1 ≤ k) {G : Graph}
    {f : GraphMap G} (h : IsCleanRep φ k G f) {d₁ d₂ : G.Letter} (hne : d₁.1 ≠ d₂.1)
    (hst : G.start d₁ = G.start d₂) (hfin : G.finish d₁ ≠ G.finish d₂)
    (hf : f.toPathMap.letterImage d₁ = f.toPathMap.letterImage d₂) :
    (∃ hred, ∃ h₁ : IsCleanRep φ k (G.fold d₁ d₂ hfin)
        ((Fold.foldMap hne hst hfin f.toPathMap (f.vmap_finish_eq hf)).toGraphMap
          (Fold.foldMap_emap_ne_nil hne hst hfin f.ne_nil _) hred),
        h₁.perron hφ = h.perron hφ) ∨
      ∃ (G' : Graph) (f' : GraphMap G') (h' : IsCleanRep φ k G' f'), h'.perron hφ < h.perron hφ := by
  have := h.nonempty
  have hE := Fold.card_E hfin
  have hV := Fold.card_V hfin
  have heul : Fintype.card (G.fold d₁ d₂ hfin).V + k = Fintype.card (G.fold d₁ d₂ hfin).E := by
    have := h.euler; omega
  have : Nonempty (G.fold d₁ d₂ hfin).E := Fintype.card_pos_iff.mp (by omega)
  set g := Fold.foldMap hne hst hfin f.toPathMap (f.vmap_finish_eq hf) with hg
  have hrow := Fold.countMatrix_row hne hfin f.toPathMap hf
  have hirr : (g.countMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
    rw [hg, Fold.countMatrix_foldMap]
    exact isIrreducible_lumpMatrix (h.irreducible hφ) _ _ (Fold.foldEdge_val hne hfin) hrow
  have hpf : perronRoot g.countMatrix hirr = h.perron hφ := by
    rw [perronRoot_congr (Fold.countMatrix_foldMap hne hst hfin f.toPathMap _) hirr]
    exact perronRoot_lumpMatrix (h.irreducible hφ) _ _ hrow _
  rcases clean_or_lt hφ hk g
      (Fold.foldMap_isHomotopyEquiv hne hst hfin ((f.graphToPathHomotopyEquiv).mp h.he) _ hf)
      (h.sameClass.trans (Fold.foldMap_sameOuterClass hne hst hfin _ _ hf))
      (Fold.connected hne hst hfin h.connected) heul hirr
      (Fold.foldMap_emap_ne_nil hne hst hfin f.ne_nil _) with ⟨hred, h₁⟩ | ⟨G', f', h', hlt⟩
  · exact Or.inl ⟨hred, h₁, hpf⟩
  · exact Or.inr ⟨G', f', h', hpf ▸ hlt⟩

end TrainTrack
