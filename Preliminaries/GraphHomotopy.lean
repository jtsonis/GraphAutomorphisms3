import Preliminaries.TrainTrack

/-!
# Homotopy of graph maps

Maps between (possibly different) graphs and homotopies between them, stated combinatorially,
following Lyman, *Train track maps on graphs of groups* (§1, with trivial vertex groups).

A `PathMap G H` sends vertices to vertices and each edge to an edge path (possibly empty, not
necessarily reduced) between the images of its endpoints. Two maps `f g : PathMap G H` are
`Homotopic` if there are paths `γ v` from `f v` to `g v` with `f(e) · γ(τ e) ≃ γ(ι e) · g(e)`
rel endpoints for every edge `e`, i.e. a natural isomorphism between the induced functors on
fundamental groupoids. Lyman's two moves for graphs (replace an edge image by a path homotopic to
it rel endpoints, and pull the image of a vertex across an edge) are special cases:
`homotopic_tighten` and `homotopic_conj`.

## Main definitions

* `PathMap G H`, `PathMap.id`, `PathMap.comp`, `PathMap.freeHom`
* `PathMap.Homotopic` (an equivalence relation, compatible with composition on both sides)
* `PathMap.IsHomotopyEquiv`: there is a homotopy inverse
* `GraphMap.toPathMap`

## Main results

* `PathMap.Homotopic.refl`, `.symm`, `.trans`, `PathMap.homotopic_equivalence`
* `PathMap.Homotopic.comp_left`, `PathMap.Homotopic.comp_right`
* `PathMap.Homotopic.mk_mapPath`: naturality along every path
* `PathMap.homotopic_tighten`, `PathMap.homotopic_conj`: Lyman's moves
* `GraphMap.graphToPathHomotopyEquiv`: a self-map is a homotopy equivalence in the sense of
  `GraphMap.IsHomotopyEquiv` (bijective on reduced paths) iff it has a homotopy inverse
  (`GraphMap.isHomotopyEquiv_of_toPathMap`, `GraphMap.toPathMap_isHomotopyEquiv`)
-/

namespace TrainTrack

/-! ## Maps between graphs -/

/-- A map of graphs: vertices go to vertices and each edge goes to an edge path (possibly empty,
not necessarily reduced) between the images of its endpoints. -/
structure PathMap (G H : Graph) where
  vmap : G.V → H.V
  emap : G.E → List H.Letter
  isPath : ∀ e, H.IsPath (vmap (G.src e)) (vmap (G.tgt e)) (emap e)

namespace PathMap

variable {G H K L : Graph}

section Basic

variable (f : PathMap G H)

/-- Image of an oriented edge. -/
def letterImage (a : G.Letter) : List H.Letter :=
  if a.2 then f.emap a.1 else FreeGroup.invRev (f.emap a.1)

/-- Image of an edge path (concatenated, *not* reduced). -/
def mapPath (l : List G.Letter) : List H.Letter := l.flatMap f.letterImage

/-- The homomorphism of free groups on the edges induced by `f`. -/
def freeHom : FreeGroup G.E →* FreeGroup H.E := FreeGroup.lift fun e => FreeGroup.mk (f.emap e)

lemma mapPath_nil : f.mapPath [] = [] := rfl

lemma mapPath_cons (a : G.Letter) (l : List G.Letter) :
    f.mapPath (a :: l) = f.letterImage a ++ f.mapPath l := by
  simp [mapPath]

lemma mapPath_append (l₁ l₂ : List G.Letter) :
    f.mapPath (l₁ ++ l₂) = f.mapPath l₁ ++ f.mapPath l₂ := by
  simp [mapPath]

lemma freeHom_mk_letter (a : G.Letter) :
    f.freeHom (FreeGroup.mk [a]) = FreeGroup.mk (f.letterImage a) := by
  rcases a with ⟨x, b⟩
  cases b
  · simp [letterImage, freeHom, ← FreeGroup.inv_mk, FreeGroup.mk_eq_inv_of]
  · simp [letterImage, freeHom, FreeGroup.mk_eq_of]

lemma mk_mapPath (l : List G.Letter) :
    FreeGroup.mk (f.mapPath l) = f.freeHom (FreeGroup.mk l) := by
  induction l with
  | nil => simp [mapPath_nil, ← FreeGroup.one_eq_mk]
  | cons a l ih =>
    rw [mapPath_cons, ← FreeGroup.mul_mk, ih, Graph.mk_cons_eq, map_mul, freeHom_mk_letter]

lemma isPath_letterImage (a : G.Letter) :
    H.IsPath (f.vmap (G.start a)) (f.vmap (G.finish a)) (f.letterImage a) := by
  rcases a with ⟨e, b⟩
  cases b
  · simpa [letterImage, Graph.start, Graph.finish] using Graph.isPath_invRev (f.isPath e)
  · simpa [letterImage, Graph.start, Graph.finish] using f.isPath e

lemma isPath_mapPath {u w : G.V} {l : List G.Letter} (h : G.IsPath u w l) :
    H.IsPath (f.vmap u) (f.vmap w) (f.mapPath l) := by
  induction l generalizing u with
  | nil => simp only [Graph.isPath_nil] at h; subst h; simp [mapPath]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h
    subst h1
    rw [mapPath_cons]
    exact Graph.isPath_append.mpr ⟨_, f.isPath_letterImage a, ih h2⟩

end Basic

/-! ## Identity and composition -/

/-- The identity map. -/
def id (G : Graph) : PathMap G G where
  vmap v := v
  emap e := [(e, true)]
  isPath e := by simp [Graph.start, Graph.finish]

/-- Composition `g ∘ f`. -/
def comp (g : PathMap H K) (f : PathMap G H) : PathMap G K where
  vmap v := g.vmap (f.vmap v)
  emap e := g.mapPath (f.emap e)
  isPath e := g.isPath_mapPath (f.isPath e)

@[simp] lemma id_vmap (v : G.V) : (id G).vmap v = v := rfl

@[simp] lemma comp_vmap (g : PathMap H K) (f : PathMap G H) (v : G.V) :
    (g.comp f).vmap v = g.vmap (f.vmap v) := rfl

lemma freeHom_id : (id G).freeHom = MonoidHom.id _ := by
  ext e
  simp [freeHom, id, FreeGroup.mk_eq_of]

lemma freeHom_comp (g : PathMap H K) (f : PathMap G H) :
    (g.comp f).freeHom = g.freeHom.comp f.freeHom := by
  refine FreeGroup.ext_hom _ _ fun e => ?_
  change FreeGroup.lift (fun e => FreeGroup.mk (g.mapPath (f.emap e))) (FreeGroup.of e) =
    g.freeHom (FreeGroup.lift (fun e => FreeGroup.mk (f.emap e)) (FreeGroup.of e))
  rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, mk_mapPath]

lemma mk_comp_mapPath (g : PathMap H K) (f : PathMap G H) (l : List G.Letter) :
    FreeGroup.mk ((g.comp f).mapPath l) = g.freeHom (FreeGroup.mk (f.mapPath l)) := by
  rw [mk_mapPath, freeHom_comp, MonoidHom.comp_apply, ← mk_mapPath]

/-! ## Homotopy -/

/-- `f` and `g` are homotopic: there are paths `γ v` from `f v` to `g v` such that for every edge
`e`, `f(e) · γ(τ e)` and `γ(ι e) · g(e)` are homotopic rel endpoints (equal in the free group on the
edges, which for paths with the same endpoints is homotopy rel endpoints). -/
def Homotopic (f g : PathMap G H) : Prop :=
  ∃ γ : G.V → List H.Letter, (∀ v, H.IsPath (f.vmap v) (g.vmap v) (γ v)) ∧
    ∀ e, FreeGroup.mk (f.emap e) * FreeGroup.mk (γ (G.tgt e)) =
      FreeGroup.mk (γ (G.src e)) * FreeGroup.mk (g.emap e)

namespace Homotopic

variable {f g k : PathMap G H}

theorem refl (f : PathMap G H) : Homotopic f f :=
  ⟨fun _ => [], fun v => by simp, fun e => by simp [← FreeGroup.one_eq_mk]⟩

theorem symm (h : Homotopic f g) : Homotopic g f := by
  obtain ⟨γ, hγ, he⟩ := h
  refine ⟨fun v => FreeGroup.invRev (γ v), fun v => Graph.isPath_invRev (hγ v), fun e => ?_⟩
  simp only [← FreeGroup.inv_mk]
  have := he e
  calc FreeGroup.mk (g.emap e) * (FreeGroup.mk (γ (G.tgt e)))⁻¹
      = (FreeGroup.mk (γ (G.src e)))⁻¹ * (FreeGroup.mk (γ (G.src e)) * FreeGroup.mk (g.emap e)) *
          (FreeGroup.mk (γ (G.tgt e)))⁻¹ := by group
    _ = (FreeGroup.mk (γ (G.src e)))⁻¹ * FreeGroup.mk (f.emap e) := by rw [← this]; group

theorem trans (h₁ : Homotopic f g) (h₂ : Homotopic g k) : Homotopic f k := by
  obtain ⟨γ, hγ, he⟩ := h₁
  obtain ⟨δ, hδ, hd⟩ := h₂
  refine ⟨fun v => γ v ++ δ v, fun v => Graph.isPath_append.mpr ⟨_, hγ v, hδ v⟩, fun e => ?_⟩
  simp only [← FreeGroup.mul_mk]
  rw [← mul_assoc, he e, mul_assoc, hd e, mul_assoc]

/-- Naturality along a single oriented edge. -/
lemma mk_letter (γ' : G.V → List H.Letter) (h : ∀ e, FreeGroup.mk (f.emap e) * FreeGroup.mk (γ' (G.tgt e)) =
      FreeGroup.mk (γ' (G.src e)) * FreeGroup.mk (g.emap e)) (a : G.Letter) :
    FreeGroup.mk (f.letterImage a) * FreeGroup.mk (γ' (G.finish a)) =
      FreeGroup.mk (γ' (G.start a)) * FreeGroup.mk (g.letterImage a) := by
  rcases a with ⟨x, b⟩
  cases b
  · simp only [letterImage, Bool.false_eq_true, ite_false, ← FreeGroup.inv_mk]
    change (FreeGroup.mk (f.emap x))⁻¹ * FreeGroup.mk (γ' (G.src x)) =
      FreeGroup.mk (γ' (G.tgt x)) * (FreeGroup.mk (g.emap x))⁻¹
    have := h x
    calc (FreeGroup.mk (f.emap x))⁻¹ * FreeGroup.mk (γ' (G.src x))
        = (FreeGroup.mk (f.emap x))⁻¹ * (FreeGroup.mk (γ' (G.src x)) * FreeGroup.mk (g.emap x)) *
            (FreeGroup.mk (g.emap x))⁻¹ := by group
      _ = FreeGroup.mk (γ' (G.tgt x)) * (FreeGroup.mk (g.emap x))⁻¹ := by rw [← this]; group
  · simpa [letterImage, Graph.start, Graph.finish] using h x

/-- **Naturality along paths.** If `f ≃ g` via `γ`, then for every path `l` from `u` to `w`,
`f(l) · γ w ≃ γ u · g(l)` rel endpoints. -/
lemma mk_mapPath_of (γ' : G.V → List H.Letter)
    (h : ∀ e, FreeGroup.mk (f.emap e) * FreeGroup.mk (γ' (G.tgt e)) =
      FreeGroup.mk (γ' (G.src e)) * FreeGroup.mk (g.emap e))
    {u w : G.V} {l : List G.Letter} (hl : G.IsPath u w l) :
    FreeGroup.mk (f.mapPath l) * FreeGroup.mk (γ' w) =
      FreeGroup.mk (γ' u) * FreeGroup.mk (g.mapPath l) := by
  induction l generalizing u with
  | nil => simp only [Graph.isPath_nil] at hl; subst hl; simp [mapPath_nil, ← FreeGroup.one_eq_mk]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := hl
    subst h1
    rw [mapPath_cons, mapPath_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_assoc, ih h2,
      ← mul_assoc, mk_letter γ' h a, mul_assoc]

theorem comp_left (h : Homotopic f g) (q : PathMap H K) : Homotopic (q.comp f) (q.comp g) := by
  obtain ⟨γ, hγ, he⟩ := h
  refine ⟨fun v => q.mapPath (γ v), fun v => q.isPath_mapPath (hγ v), fun e => ?_⟩
  simp only [comp, mk_mapPath, ← map_mul, he e]

theorem comp_right (h : Homotopic f g) (p : PathMap L G) : Homotopic (f.comp p) (g.comp p) := by
  obtain ⟨γ, hγ, he⟩ := h
  exact ⟨fun v => γ (p.vmap v), fun v => hγ (p.vmap v),
    fun e => mk_mapPath_of γ he (p.isPath e)⟩

end Homotopic

theorem homotopic_equivalence : Equivalence (@Homotopic G H) :=
  ⟨Homotopic.refl, Homotopic.symm, Homotopic.trans⟩

/-! ## Lyman's moves -/

/-- Tightening: every edge image is replaced by its reduced form. -/
def tighten (f : PathMap G H) : PathMap G H where
  vmap := f.vmap
  emap e := FreeGroup.reduce (f.emap e)
  isPath e := Graph.isPath_reduce (f.isPath e)

/-- Lyman's first move (in the form used here): tightening is a homotopy. -/
theorem homotopic_tighten (f : PathMap G H) : Homotopic f f.tighten :=
  ⟨fun _ => [], fun v => by simp [tighten],
    fun e => by simp [tighten, FreeGroup.reduce.self, ← FreeGroup.one_eq_mk]⟩

/-- Moving vertex images along paths: given new vertex images `vmap'` and paths `δ u` from
`vmap' u` to `f u`, each edge `e` is sent to `δ(ι e) · f(e) · δ(τ e)⁻¹`. -/
def conj (f : PathMap G H) (vmap' : G.V → H.V) (δ : G.V → List H.Letter)
    (hδ : ∀ v, H.IsPath (vmap' v) (f.vmap v) (δ v)) : PathMap G H where
  vmap := vmap'
  emap e := δ (G.src e) ++ f.emap e ++ FreeGroup.invRev (δ (G.tgt e))
  isPath e := Graph.isPath_append.mpr ⟨_, Graph.isPath_append.mpr ⟨_, hδ _, f.isPath e⟩,
    Graph.isPath_invRev (hδ _)⟩

/-- Lyman's second move (pulling the image of a vertex across an edge, or more generally along a
path) is a homotopy. -/
theorem homotopic_conj (f : PathMap G H) (vmap' : G.V → H.V) (δ : G.V → List H.Letter)
    (hδ : ∀ v, H.IsPath (vmap' v) (f.vmap v) (δ v)) : Homotopic (f.conj vmap' δ hδ) f := by
  refine ⟨δ, hδ, fun e => ?_⟩
  simp only [conj, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  group

/-! ## Homotopy equivalences -/

/-- `f` is a homotopy equivalence: it has a homotopy inverse. -/
def IsHomotopyEquiv (f : PathMap G H) : Prop :=
  ∃ g : PathMap H G, Homotopic (g.comp f) (id G) ∧ Homotopic (f.comp g) (id H)

lemma mk_mapPath_id (l : List G.Letter) :
    FreeGroup.mk ((id G).mapPath l) = FreeGroup.mk l := by
  rw [mk_mapPath, freeHom_id]; rfl

/-- If `q ∘ p ≃ id` then `p` is faithful on paths: two paths with the same endpoints and the same
image are homotopic rel endpoints. -/
lemma faithful_of_homotopic_id {p : PathMap G H} {q : PathMap H G}
    (h : Homotopic (q.comp p) (id G)) {u w : G.V} {l₁ l₂ : List G.Letter}
    (h₁ : G.IsPath u w l₁) (h₂ : G.IsPath u w l₂)
    (heq : FreeGroup.mk (p.mapPath l₁) = FreeGroup.mk (p.mapPath l₂)) :
    FreeGroup.mk l₁ = FreeGroup.mk l₂ := by
  obtain ⟨γ, -, he⟩ := h
  have n₁ := Homotopic.mk_mapPath_of γ he h₁
  have n₂ := Homotopic.mk_mapPath_of γ he h₂
  rw [mk_mapPath_id] at n₁
  rw [mk_mapPath_id] at n₂
  have hc : FreeGroup.mk ((q.comp p).mapPath l₁) = FreeGroup.mk ((q.comp p).mapPath l₂) := by
    rw [mk_comp_mapPath, mk_comp_mapPath, heq]
  rw [hc, n₂] at n₁
  exact (mul_left_cancel n₁).symm

/-! ## Composition up to homotopy -/

/-- Two maps with the same vertex map whose edge images agree in the free group are homotopic
(through the constant paths). -/
theorem homotopic_of_mk_eq {f g : PathMap G H} (hv : ∀ v, f.vmap v = g.vmap v)
    (he : ∀ e, FreeGroup.mk (f.emap e) = FreeGroup.mk (g.emap e)) : Homotopic f g :=
  ⟨fun _ => [], fun v => by simp [hv v], fun e => by simp [he e, ← FreeGroup.one_eq_mk]⟩

theorem homotopic_comp_assoc (h : PathMap K L) (g : PathMap H K) (f : PathMap G H) :
    Homotopic ((h.comp g).comp f) (h.comp (g.comp f)) :=
  homotopic_of_mk_eq (fun _ => rfl) fun e => by
    change FreeGroup.mk ((h.comp g).mapPath (f.emap e)) = FreeGroup.mk (h.mapPath (g.mapPath (f.emap e)))
    rw [mk_comp_mapPath, mk_mapPath h]

theorem homotopic_id_comp (f : PathMap G H) : Homotopic ((id H).comp f) f :=
  homotopic_of_mk_eq (fun _ => rfl) fun e => mk_mapPath_id (f.emap e)

theorem homotopic_comp_id (f : PathMap G H) : Homotopic (f.comp (id G)) f :=
  homotopic_of_mk_eq (fun _ => rfl) fun e => by
    change FreeGroup.mk (f.mapPath [(e, true)]) = _
    simp [mapPath, letterImage]

theorem Homotopic.comp {f f' : PathMap G H} {g g' : PathMap H K} (hf : Homotopic f f')
    (hg : Homotopic g g') : Homotopic (g.comp f) (g'.comp f') :=
  (hf.comp_left g).trans (hg.comp_right f')

/-- `id` is a homotopy equivalence. -/
theorem isHomotopyEquiv_id (G : Graph) : (id G).IsHomotopyEquiv :=
  ⟨id G, homotopic_id_comp _, homotopic_id_comp _⟩

/-- Homotopy equivalences compose. -/
theorem IsHomotopyEquiv.comp {f : PathMap G H} {g : PathMap H K} (hf : f.IsHomotopyEquiv)
    (hg : g.IsHomotopyEquiv) : (g.comp f).IsHomotopyEquiv := by
  obtain ⟨f', hf₁, hf₂⟩ := hf
  obtain ⟨g', hg₁, hg₂⟩ := hg
  refine ⟨f'.comp g', ?_, ?_⟩
  · -- `(f' g') (g f) ≃ f' ((g' g) f) ≃ f' (id f) ≃ f' f ≃ id`
    refine (homotopic_comp_assoc _ _ _).trans ?_
    refine (Homotopic.comp ((homotopic_comp_assoc _ _ _).symm.trans
      ((hg₁.comp_right f).trans (homotopic_id_comp f))) (Homotopic.refl f')).trans hf₁
  · refine (homotopic_comp_assoc _ _ _).trans ?_
    refine (Homotopic.comp ((homotopic_comp_assoc _ _ _).symm.trans
      ((hf₂.comp_right g').trans (homotopic_id_comp g'))) (Homotopic.refl g)).trans hg₂

/-- A homotopy inverse is a homotopy equivalence. -/
theorem IsHomotopyEquiv.symm {f : PathMap G H} {g : PathMap H G}
    (h₁ : Homotopic (g.comp f) (id G)) (h₂ : Homotopic (f.comp g) (id H)) :
    g.IsHomotopyEquiv :=
  ⟨f, h₂, h₁⟩

/-- Homotopy equivalence is invariant under homotopy. -/
theorem IsHomotopyEquiv.of_homotopic {f f' : PathMap G H} (hf : f.IsHomotopyEquiv)
    (h : Homotopic f f') : f'.IsHomotopyEquiv := by
  obtain ⟨g, h₁, h₂⟩ := hf
  exact ⟨g, ((Homotopic.refl g).comp_right f' |>.trans
    ((h.symm.comp_left g))).trans h₁, ((h.symm.comp_right g)).trans h₂⟩

end PathMap

/-! ## Self-maps -/

namespace GraphMap

variable {G : Graph}

/-- A `GraphMap` as a `PathMap`. -/
def toPathMap (f : GraphMap G) : PathMap G G where
  vmap := f.vmap
  emap := f.emap
  isPath := f.isPath

lemma toPathMap_mapPath (f : GraphMap G) (l : List G.Letter) :
    f.toPathMap.mapPath l = f.mapPath l := rfl

/-- **A self-map with a homotopy inverse is a homotopy equivalence** in the sense of
`GraphMap.IsHomotopyEquiv`: `l ↦ reduce (f l)` is a bijection from reduced paths `u → w` to
reduced paths `f u → f w`. -/
theorem isHomotopyEquiv_of_toPathMap (f : GraphMap G) (hf : f.toPathMap.IsHomotopyEquiv) :
    f.IsHomotopyEquiv := by
  obtain ⟨g, hgf, hfg⟩ := hf
  have hred : ∀ {l : List G.Letter}, FreeGroup.IsReduced l → FreeGroup.reduce l = l :=
    fun h => h.reduce_eq
  -- two reduced words with the same image in the free group are equal
  have word_eq : ∀ {l₁ l₂ : List G.Letter}, FreeGroup.IsReduced l₁ → FreeGroup.IsReduced l₂ →
      FreeGroup.mk l₁ = FreeGroup.mk l₂ → l₁ = l₂ := by
    intro l₁ l₂ h₁ h₂ h
    have := congrArg FreeGroup.toWord h
    rwa [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hred h₁, hred h₂] at this
  intro u w
  refine ⟨fun l hl => ⟨Graph.isPath_reduce (f.isPath_mapPath hl.1),
    FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩, ?_, ?_⟩
  · -- injective: `g ∘ f ≃ id` makes `f` faithful
    intro l₁ h₁ l₂ h₂ h
    have h0 : FreeGroup.reduce (f.mapPath l₁) = FreeGroup.reduce (f.mapPath l₂) := h
    have h3 := congrArg FreeGroup.mk h0
    rw [FreeGroup.reduce.self, FreeGroup.reduce.self] at h3
    exact word_eq h₁.2 h₂.2 (PathMap.faithful_of_homotopic_id hgf h₁.1 h₂.1 h3)
  · -- surjective
    intro l' hl'
    obtain ⟨γ, hγ, he⟩ := hgf
    set m := FreeGroup.invRev (γ u) ++ g.mapPath l' ++ γ w with hm
    have hmp : G.IsPath u w m :=
      Graph.isPath_append.mpr ⟨g.vmap (f.vmap w), Graph.isPath_append.mpr
        ⟨g.vmap (f.vmap u), Graph.isPath_invRev (hγ u), g.isPath_mapPath hl'.1⟩, hγ w⟩
    refine ⟨FreeGroup.reduce m, ⟨Graph.isPath_reduce hmp,
      FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩, ?_⟩
    change FreeGroup.reduce (f.mapPath (FreeGroup.reduce m)) = l'
    have hfm := f.isPath_mapPath (Graph.isPath_reduce hmp)
    refine word_eq (FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem) hl'.2 ?_
    rw [FreeGroup.reduce.self]
    -- `g` is faithful because `f ∘ g ≃ id`; compare the `g`-images
    refine PathMap.faithful_of_homotopic_id (p := g) (q := f.toPathMap) hfg
      (u := f.vmap u) (w := f.vmap w) hfm hl'.1 ?_
    have nat := PathMap.Homotopic.mk_mapPath_of γ he (Graph.isPath_reduce hmp)
    rw [PathMap.mk_mapPath_id, FreeGroup.reduce.self] at nat
    have hc : FreeGroup.mk (g.mapPath (f.mapPath (FreeGroup.reduce m))) =
        FreeGroup.mk ((g.comp f.toPathMap).mapPath (FreeGroup.reduce m)) := by
      rw [PathMap.mk_comp_mapPath, toPathMap_mapPath, PathMap.mk_mapPath]
    rw [hc]
    have hmk : FreeGroup.mk m = (FreeGroup.mk (γ u))⁻¹ * FreeGroup.mk (g.mapPath l') *
        FreeGroup.mk (γ w) := by
      rw [hm, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.inv_mk]
    calc FreeGroup.mk ((g.comp f.toPathMap).mapPath (FreeGroup.reduce m))
        = FreeGroup.mk ((g.comp f.toPathMap).mapPath (FreeGroup.reduce m)) *
            FreeGroup.mk (γ w) * (FreeGroup.mk (γ w))⁻¹ := by group
      _ = FreeGroup.mk (γ u) * FreeGroup.mk m * (FreeGroup.mk (γ w))⁻¹ := by
          rw [nat]
      _ = FreeGroup.mk (g.mapPath l') := by rw [hmk]; group

lemma mk_toPathMap_mapPath (f : GraphMap G) (l : List G.Letter) :
    FreeGroup.mk (f.mapPath l) = f.toPathMap.freeHom (FreeGroup.mk l) := by
  rw [← toPathMap_mapPath, PathMap.mk_mapPath]

/-- A homotopy equivalence is faithful on paths: two paths with the same endpoints whose images
are homotopic rel endpoints are themselves homotopic rel endpoints. -/
lemma faithful_of_isHomotopyEquiv {f : GraphMap G} (hf : f.IsHomotopyEquiv) {a b : G.V}
    {l₁ l₂ : List G.Letter} (h₁ : G.IsPath a b l₁) (h₂ : G.IsPath a b l₂)
    (heq : FreeGroup.mk (f.mapPath l₁) = FreeGroup.mk (f.mapPath l₂)) :
    FreeGroup.mk l₁ = FreeGroup.mk l₂ := by
  have hr : ∀ {l : List G.Letter}, G.IsPath a b l →
      FreeGroup.reduce l ∈ {l | G.IsPath a b l ∧ FreeGroup.IsReduced l} := fun h =>
    ⟨Graph.isPath_reduce h, FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩
  have himg : ∀ l : List G.Letter, FreeGroup.reduce (f.mapPath (FreeGroup.reduce l)) =
      (FreeGroup.mk (f.mapPath l)).toWord := by
    intro l
    rw [← FreeGroup.toWord_mk, mk_toPathMap_mapPath, mk_toPathMap_mapPath, FreeGroup.reduce.self]
  have h := (hf a b).injOn (hr h₁) (hr h₂) (by
    show FreeGroup.reduce _ = FreeGroup.reduce _
    rw [himg, himg, heq])
  calc FreeGroup.mk l₁ = FreeGroup.mk (FreeGroup.reduce l₁) := FreeGroup.reduce.self.symm
    _ = FreeGroup.mk (FreeGroup.reduce l₂) := by rw [h]
    _ = FreeGroup.mk l₂ := FreeGroup.reduce.self

/-- Paths between images are images of paths, up to homotopy rel endpoints. -/
lemma exists_preimage_of_isHomotopyEquiv {f : GraphMap G} (hf : f.IsHomotopyEquiv) {a b : G.V}
    {t : List G.Letter} (ht : G.IsPath (f.vmap a) (f.vmap b) t) :
    ∃ p, G.IsPath a b p ∧ FreeGroup.mk (f.mapPath p) = FreeGroup.mk t := by
  obtain ⟨p, hp, hpt⟩ := (hf a b).surjOn
    ⟨Graph.isPath_reduce ht, FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩
  refine ⟨p, hp.1, ?_⟩
  have := congrArg FreeGroup.mk hpt
  simp only [FreeGroup.reduce.self] at this
  exact this

/-- **Conversely, a homotopy equivalence in the sense of `GraphMap.IsHomotopyEquiv` has a homotopy
inverse.** The inverse sends a vertex `x` to a vertex `v x` whose image is joined to `x` by a path
`δ x` (`exists_path_vmap`), and an edge `e` to a path whose image is `δ(ι e) · e · δ(τ e)⁻¹`. -/
theorem toPathMap_isHomotopyEquiv (f : GraphMap G) (hf : f.IsHomotopyEquiv) :
    f.toPathMap.IsHomotopyEquiv := by
  choose vx δ hδ using f.exists_path_vmap hf
  have hedge : ∀ e : G.E, ∃ p, G.IsPath (vx (G.src e)) (vx (G.tgt e)) p ∧
      FreeGroup.mk (f.mapPath p) =
        FreeGroup.mk (δ (G.src e) ++ [(e, true)] ++ FreeGroup.invRev (δ (G.tgt e))) := by
    intro e
    refine exists_preimage_of_isHomotopyEquiv hf (Graph.isPath_append.mpr ⟨G.tgt e,
      Graph.isPath_append.mpr ⟨G.src e, hδ _, ?_⟩, Graph.isPath_invRev (hδ _)⟩)
    simp [Graph.start, Graph.finish]
  choose P hP using hedge
  let g : PathMap G G := { vmap := vx, emap := P, isPath := fun e => (hP e).1 }
  -- `f ∘ g ≃ id` via `δ`
  have hfg : ∀ e : G.E, FreeGroup.mk ((f.toPathMap.comp g).emap e) * FreeGroup.mk (δ (G.tgt e)) =
      FreeGroup.mk (δ (G.src e)) * FreeGroup.mk ((PathMap.id G).emap e) := by
    intro e
    change FreeGroup.mk (f.mapPath (P e)) * _ = _
    rw [(hP e).2, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    simp only [PathMap.id]
    group
  have hvert : ∀ v : G.V, ∃ q, G.IsPath (vx (f.vmap v)) v q ∧
      FreeGroup.mk (f.mapPath q) = FreeGroup.mk (δ (f.vmap v)) :=
    fun v => exists_preimage_of_isHomotopyEquiv hf (hδ _)
  choose Q hQ using hvert
  refine ⟨g, ⟨Q, fun v => (hQ v).1, fun e => ?_⟩, ⟨δ, hδ, hfg⟩⟩
  -- `g ∘ f ≃ id` via `Q`: compare `f`-images and use faithfulness
  have hm := f.isPath e
  have hgm : G.IsPath (vx (f.vmap (G.src e))) (vx (f.vmap (G.tgt e))) (g.mapPath (f.emap e)) :=
    g.isPath_mapPath hm
  have hl₁ : G.IsPath (vx (f.vmap (G.src e))) (G.tgt e) (g.mapPath (f.emap e) ++ Q (G.tgt e)) :=
    Graph.isPath_append.mpr ⟨_, hgm, (hQ _).1⟩
  have hl₂ : G.IsPath (vx (f.vmap (G.src e))) (G.tgt e) (Q (G.src e) ++ [(e, true)]) :=
    Graph.isPath_append.mpr ⟨_, (hQ _).1, by simp [Graph.start, Graph.finish]⟩
  have key := faithful_of_isHomotopyEquiv hf hl₁ hl₂ ?_
  · rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk] at key
    exact key
  -- the two `f`-images agree
  have nat := PathMap.Homotopic.mk_mapPath_of δ hfg hm
  rw [PathMap.mk_mapPath_id] at nat
  have hcomp : FreeGroup.mk (f.mapPath (g.mapPath (f.emap e))) =
      FreeGroup.mk ((f.toPathMap.comp g).mapPath (f.emap e)) := by
    rw [PathMap.mk_comp_mapPath, PathMap.mk_mapPath, mk_toPathMap_mapPath, PathMap.mk_mapPath]
  have happ : ∀ l₁ l₂ : List G.Letter, f.mapPath (l₁ ++ l₂) = f.mapPath l₁ ++ f.mapPath l₂ := by
    intro l₁ l₂; simp [GraphMap.mapPath]
  rw [happ, happ, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hcomp, (hQ _).2,
    (hQ _).2, nat]
  have : FreeGroup.mk (f.mapPath [(e, true)]) = FreeGroup.mk (f.emap e) := by
    simp [mapPath, letterImage]
  rw [this]

/-- **Homotopy equivalence, two ways.** A self-map is a homotopy equivalence in the sense of
`GraphMap.IsHomotopyEquiv` (bijective on reduced paths) iff it has a homotopy inverse. -/
theorem graphToPathHomotopyEquiv (f : GraphMap G) :
    f.IsHomotopyEquiv ↔ f.toPathMap.IsHomotopyEquiv :=
  ⟨f.toPathMap_isHomotopyEquiv, f.isHomotopyEquiv_of_toPathMap⟩

end GraphMap

end TrainTrack
