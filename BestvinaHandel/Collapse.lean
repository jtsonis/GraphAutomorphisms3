import BestvinaHandel.Marking

/-!
# Collapsing an edge

Collapsing a non-loop oriented edge `d` of `G`: its terminal vertex `finish d` is merged into its
initial vertex `start d`, and the edge `d.1` is removed. This is the basic move behind valence-one
homotopies, collapses of pretrivial and invariant forests, and valence-two homotopies
(Bestvina–Handel, pp. 12–13).

## Main definitions

* `Graph.Connected`, `Graph.collapse G d hd`
* `Collapse.collapseMap`, `Collapse.liftMap`: the collapse `G → G/d` and its homotopy inverse
* `Collapse.conj f`: the self-map `q ∘ f ∘ s` of `G/d` induced by a self-map `f` of `G`
* `PathMap.countMatrix`: the transition matrix of a `PathMap` (edge images need not be reduced)

## Main results

* `Collapse.isHomotopyEquiv_collapseMap`, `Collapse.conj_sameOuterClass`
* `Collapse.countMatrix_conj`: `M'(x, y) = M(x, y) + n(x) M(d, y)`, where `n(x)` counts the ends of
  `x` at the removed vertex
* `Collapse.connected`, `Collapse.card_E`, `Collapse.card_V`
* `Collapse.noCycleIn`, `Collapse.isInvariantSet`: invariant forests survive collapsing one of
  their edges
-/

namespace TrainTrack

namespace Graph

variable (G : Graph)

/-- `G` is connected: any two vertices are joined by an edge path. -/
def Connected : Prop := ∀ u w : G.V, ∃ l, G.IsPath u w l

/-- No nontrivial reduced closed path runs entirely in the edge set `S` (`S` spans a forest, or is
empty). -/
def NoCycleIn (S : Set G.E) : Prop :=
  ∀ (v : G.V) (l : List G.Letter), G.IsPath v v l → FreeGroup.IsReduced l → l ≠ [] →
    ∃ a ∈ l, a.1 ∉ S

lemma isForest_iff (S : Set G.E) : G.IsForest S ↔ S.Nonempty ∧ G.NoCycleIn S := Iff.rfl

variable {G}

/-- The vertex of `G/d` that a vertex of `G` goes to. -/
def collapseV (d : G.Letter) (hd : G.start d ≠ G.finish d) (v : G.V) :
    {v : G.V // v ≠ G.finish d} :=
  if h : v = G.finish d then ⟨G.start d, hd⟩ else ⟨v, h⟩

variable (G)

/-- `G` with the non-loop oriented edge `d` collapsed: the vertex `finish d` is merged into
`start d` and the edge `d.1` is removed. -/
abbrev collapse (d : G.Letter) (hd : G.start d ≠ G.finish d) : Graph where
  V := {v : G.V // v ≠ G.finish d}
  E := {e : G.E // e ≠ d.1}
  src e := collapseV d hd (G.src e.1)
  tgt e := collapseV d hd (G.tgt e.1)

end Graph

namespace PathMap

variable {G : Graph}

/-- The transition matrix of a self-map `f` given by edge paths (not necessarily reduced):
`M x y` counts the occurrences of `y` (either orientation) in `f x`. -/
def countMatrix (f : PathMap G G) : Matrix G.E G.E ℕ :=
  fun x y => (f.emap x).countP (fun a => a.1 = y)

lemma countP_invRev {E : Type*} [DecidableEq E] (l : List (E × Bool)) (y : E) :
    (FreeGroup.invRev l).countP (fun a => a.1 = y) = l.countP (fun a => a.1 = y) := by
  simp [FreeGroup.invRev, List.countP_reverse, List.countP_map, Function.comp_def]

variable {H : Graph}

/-- Letter count of an image path: each letter `a` contributes the count of `f a.1`. -/
lemma countP_mapPath (f : PathMap G H) (l : List G.Letter) (y : H.E) :
    (f.mapPath l).countP (fun a => a.1 = y) =
      (l.map fun a => (f.emap a.1).countP (fun b => b.1 = y)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [mapPath_cons, List.countP_append, ih, List.map_cons, List.sum_cons]
    congr 1
    unfold letterImage
    split_ifs
    · rfl
    · exact countP_invRev _ _

lemma mem_invRev {E : Type*} {l : List (E × Bool)} {a : E × Bool} (h : a ∈ FreeGroup.invRev l) :
    ∃ c ∈ l, c.1 = a.1 := by
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, hc, rfl⟩

/-- Every letter of an image path comes from the image of a letter. -/
lemma mem_mapPath (f : PathMap G H) {l : List G.Letter} {a : H.Letter} (h : a ∈ f.mapPath l) :
    ∃ b ∈ l, ∃ c ∈ f.emap b.1, c.1 = a.1 := by
  simp only [mapPath, List.mem_flatMap] at h
  obtain ⟨b, hb, ha⟩ := h
  refine ⟨b, hb, ?_⟩
  unfold letterImage at ha
  split_ifs at ha
  · exact ⟨a, ha, rfl⟩
  · exact mem_invRev ha

/-- `S` is `f`-invariant: `f` maps each edge of `S` to a path in `S`. -/
def IsInvariantSet (f : PathMap G G) (S : Set G.E) : Prop := ∀ e ∈ S, ∀ a ∈ f.emap e, a.1 ∈ S

end PathMap

lemma GraphMap.isInvariant_iff {G : Graph} (f : GraphMap G) (S : Set G.E) :
    f.IsInvariant S ↔ f.toPathMap.IsInvariantSet S := Iff.rfl

lemma GraphMap.transitionMatrix_eq_countMatrix {G : Graph} (f : GraphMap G) :
    f.transitionMatrix = f.toPathMap.countMatrix := rfl

/-- A reduced word representing `1` is empty. -/
lemma FreeGroup_eq_nil_of_mk_eq_one {α : Type*} [DecidableEq α] {l : List (α × Bool)}
    (hl : FreeGroup.IsReduced l) (h : FreeGroup.mk l = 1) : l = [] := by
  have := congrArg FreeGroup.toWord h
  rwa [FreeGroup.toWord_mk, hl.reduce_eq, FreeGroup.toWord_one] at this

namespace Collapse

variable {G : Graph} {d : G.Letter} (hd : G.start d ≠ G.finish d)

lemma collapseV_finish : Graph.collapseV d hd (G.finish d) = ⟨G.start d, hd⟩ := by
  simp [Graph.collapseV]

lemma collapseV_start : Graph.collapseV d hd (G.start d) = ⟨G.start d, hd⟩ := by
  simp [Graph.collapseV, hd]

lemma collapseV_of_ne {v : G.V} (hv : v ≠ G.finish d) : Graph.collapseV d hd v = ⟨v, hv⟩ := by
  simp [Graph.collapseV, hv]

lemma collapseV_val (v : {v : G.V // v ≠ G.finish d}) : Graph.collapseV d hd v.1 = v :=
  collapseV_of_ne hd v.2

/-- The image of an oriented edge of `G` in `G/d`. -/
def colLetter (a : G.Letter) : List (G.collapse d hd).Letter :=
  if h : a.1 = d.1 then [] else [(⟨a.1, h⟩, a.2)]

/-- The image of an edge path of `G` in `G/d`. -/
def colPath (l : List G.Letter) : List (G.collapse d hd).Letter := l.flatMap (colLetter hd)

lemma colPath_cons (a : G.Letter) (l : List G.Letter) :
    colPath hd (a :: l) = colLetter hd a ++ colPath hd l := by simp [colPath]

lemma colPath_append (l₁ l₂ : List G.Letter) :
    colPath hd (l₁ ++ l₂) = colPath hd l₁ ++ colPath hd l₂ := by simp [colPath]

lemma isPath_colLetter (a : G.Letter) :
    (G.collapse d hd).IsPath (Graph.collapseV d hd (G.start a))
      (Graph.collapseV d hd (G.finish a)) (colLetter hd a) := by
  rcases a with ⟨x, b⟩
  unfold colLetter
  by_cases hx : x = d.1
  · simp only [hx, dite_true, Graph.isPath_nil]
    rcases d with ⟨y, c⟩
    simp only at hx
    subst hx
    have h1 : ∀ b c : Bool, G.start (x, b) = G.start (x, c) ∨ G.start (x, b) = G.finish (x, c) := by
      intro b c; cases b <;> cases c <;> simp [Graph.start, Graph.finish]
    have h2 : ∀ b c : Bool, G.finish (x, b) = G.start (x, c) ∨ G.finish (x, b) = G.finish (x, c) := by
      intro b c; cases b <;> cases c <;> simp [Graph.start, Graph.finish]
    have hv : ∀ v, v = G.start (x, c) ∨ v = G.finish (x, c) →
        Graph.collapseV (x, c) hd v = ⟨G.start (x, c), hd⟩ := by
      rintro v (rfl | rfl)
      · exact collapseV_start hd
      · exact collapseV_finish hd
    rw [hv _ (h1 b c), hv _ (h2 b c)]
  · simp only [hx, dite_false, Graph.isPath_cons, Graph.isPath_nil]
    cases b <;> exact ⟨rfl, rfl⟩

lemma isPath_colPath {u w : G.V} {l : List G.Letter} (h : G.IsPath u w l) :
    (G.collapse d hd).IsPath (Graph.collapseV d hd u) (Graph.collapseV d hd w) (colPath hd l) := by
  induction l generalizing u with
  | nil => simp only [Graph.isPath_nil] at h; subst h; exact rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h
    subst h1
    rw [colPath_cons]
    exact Graph.isPath_append.mpr ⟨_, isPath_colLetter hd a, ih h2⟩

lemma countP_colPath (l : List G.Letter) (y : (G.collapse d hd).E) :
    (colPath hd l).countP (fun a => a.1 = y) = l.countP (fun a => a.1 = y.1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [colPath_cons, List.countP_append, ih, List.countP_cons]
    by_cases ha : a.1 = d.1
    · have h1 : colLetter hd a = [] := by simp [colLetter, ha]
      have h2 : ¬ a.1 = y.1 := fun h => y.2 (h ▸ ha)
      simp [h1, h2]
    · have h1 : colLetter hd a = [(⟨a.1, ha⟩, a.2)] := by simp [colLetter, ha]
      have h2 : (⟨a.1, ha⟩ : {e : G.E // e ≠ d.1}) = y ↔ a.1 = y.1 := Subtype.ext_iff
      rw [h1]
      by_cases hy : a.1 = y.1
      · simp [hy]; omega
      · simp [mt h2.mp hy, hy]

lemma mem_colPath {l : List G.Letter} {a : (G.collapse d hd).Letter} (ha : a ∈ colPath hd l) :
    ∃ b ∈ l, b.1 = a.1.1 := by
  simp only [colPath, List.mem_flatMap] at ha
  obtain ⟨b, hb, ha⟩ := ha
  unfold colLetter at ha
  split_ifs at ha with h
  · simp at ha
  · simp only [List.mem_singleton] at ha
    exact ⟨b, hb, by rw [ha]⟩

/-- The collapse `G → G/d`. -/
def collapseMap : PathMap G (G.collapse d hd) where
  vmap := Graph.collapseV d hd
  emap x := colLetter hd (x, true)
  isPath x := by simpa [Graph.start, Graph.finish] using isPath_colLetter hd (x, true)

lemma colLetter_flip (a : G.Letter) :
    colLetter hd (a.1, !a.2) = FreeGroup.invRev (colLetter hd a) := by
  unfold colLetter
  split_ifs <;> simp [FreeGroup.invRev]

lemma collapseMap_mapPath (l : List G.Letter) : (collapseMap hd).mapPath l = colPath hd l := by
  unfold PathMap.mapPath colPath
  congr 1
  funext a
  rcases a with ⟨x, b⟩
  cases b
  · simpa [PathMap.letterImage, collapseMap] using (colLetter_flip hd (x, true)).symm
  · rfl

/-- The edge path of `G` over an edge of `G/d`: the edge, preceded (followed) by `d` (`d⁻¹`) where it
ends at the removed vertex. -/
def liftEdge (e : (G.collapse d hd).E) : List G.Letter :=
  (if G.src e.1 = G.finish d then [d] else []) ++ [(e.1, true)] ++
    (if G.tgt e.1 = G.finish d then [(d.1, !d.2)] else [])

lemma isPath_liftEdge (e : (G.collapse d hd).E) :
    G.IsPath ((G.collapse d hd).src e).1 ((G.collapse d hd).tgt e).1 (liftEdge hd e) := by
  unfold liftEdge
  simp only [Graph.collapseV]
  refine Graph.isPath_append.mpr ⟨G.tgt e.1, Graph.isPath_append.mpr ⟨G.src e.1, ?_, ?_⟩, ?_⟩
  · by_cases h : G.src e.1 = G.finish d
    · simp [h, Graph.start, Graph.finish]
    · simp [h]
  · simp [Graph.start, Graph.finish]
  · by_cases h : G.tgt e.1 = G.finish d
    · simp only [h, ite_true, dite_true, Graph.isPath_cons, Graph.isPath_nil]
      rcases d with ⟨x, b⟩
      cases b <;> simp [Graph.start, Graph.finish]
    · simp [h]

/-- The homotopy inverse `G/d → G` of the collapse. -/
def liftMap : PathMap (G.collapse d hd) G where
  vmap v := v.1
  emap := liftEdge hd
  isPath := isPath_liftEdge hd

lemma colPath_liftEdge (e : (G.collapse d hd).E) : colPath hd (liftEdge hd e) = [(e, true)] := by
  unfold liftEdge
  have he : e.1 ≠ d.1 := e.2
  rw [colPath_append, colPath_append]
  split_ifs <;> simp [colPath, colLetter, he]

lemma homotopic_collapse_lift :
    PathMap.Homotopic ((collapseMap hd).comp (liftMap hd)) (PathMap.id (G.collapse d hd)) := by
  refine PathMap.homotopic_of_mk_eq (fun v => collapseV_val hd v) fun e => congrArg _ ?_
  change (collapseMap hd).mapPath (liftEdge hd e) = [(e, true)]
  rw [collapseMap_mapPath, colPath_liftEdge]

lemma mk_flip_mul (a : G.Letter) :
    FreeGroup.mk [(a.1, !a.2)] * FreeGroup.mk [a] = 1 := by
  have : FreeGroup.mk [(a.1, !a.2)] = (FreeGroup.mk [a])⁻¹ := by
    rw [FreeGroup.inv_mk]; simp [FreeGroup.invRev]
  rw [this, inv_mul_cancel]

lemma homotopic_lift_collapse :
    PathMap.Homotopic ((liftMap hd).comp (collapseMap hd)) (PathMap.id G) := by
  refine ⟨fun v => if v = G.finish d then [d] else [], ?_, ?_⟩
  · intro v
    by_cases hv : v = G.finish d
    · subst hv
      simp [liftMap, collapseMap, Graph.collapseV, Graph.start, Graph.finish]
    · simp [liftMap, collapseMap, Graph.collapseV, hv]
  · intro x
    change FreeGroup.mk ((liftMap hd).mapPath (colLetter hd (x, true))) * _ = _ * _
    by_cases hx : x = d.1
    · subst hx
      simp only [colLetter, dite_true, PathMap.mapPath_nil, PathMap.id, ← FreeGroup.one_eq_mk,
        one_mul]
      rcases d with ⟨x, b⟩
      cases b
      · have h1 : G.tgt x ≠ G.src x := by simpa [Graph.start, Graph.finish] using hd
        have e1 : ((x, false) : G.Letter) = ((x, !true)) := rfl
        simp only [Graph.finish, Bool.false_eq_true, ite_false, h1, ite_true]
        rw [← FreeGroup.one_eq_mk, e1, mk_flip_mul (x, true)]
      · have h1 : G.src x ≠ G.tgt x := by simpa [Graph.start, Graph.finish] using hd
        simp [Graph.finish, h1, ← FreeGroup.one_eq_mk]
    · have hm : (liftMap hd).mapPath (colLetter hd (x, true)) = liftEdge hd ⟨x, hx⟩ := by
        simp [colLetter, hx, PathMap.mapPath, PathMap.letterImage, liftMap]
      rw [hm]
      unfold liftEdge
      simp only [PathMap.id, ← FreeGroup.mul_mk]
      by_cases hs : G.src x = G.finish d <;> by_cases ht : G.tgt x = G.finish d <;>
        simp only [hs, ht, ite_true, ite_false, ← FreeGroup.one_eq_mk, mul_one, one_mul,
          mul_assoc, mk_flip_mul]

theorem isHomotopyEquiv_collapseMap : (collapseMap hd).IsHomotopyEquiv :=
  ⟨liftMap hd, homotopic_lift_collapse hd, homotopic_collapse_lift hd⟩

/-- The self-map of `G/d` induced by a self-map `f` of `G`. -/
def conj (f : PathMap G G) : PathMap (G.collapse d hd) (G.collapse d hd) :=
  ((collapseMap hd).comp f).comp (liftMap hd)

theorem conj_sameOuterClass (f : PathMap G G) : PathMap.SameOuterClass f (conj hd f) :=
  PathMap.SameOuterClass.conj (homotopic_lift_collapse hd) (homotopic_collapse_lift hd)

theorem conj_isHomotopyEquiv {f : PathMap G G} (hf : f.IsHomotopyEquiv) :
    (conj hd f).IsHomotopyEquiv :=
  (conj_sameOuterClass hd f).isHomotopyEquiv hf

lemma conj_emap (f : PathMap G G) (e : (G.collapse d hd).E) :
    (conj hd f).emap e = ((collapseMap hd).comp f).mapPath (liftEdge hd e) := rfl

/-- The transition matrix of the induced map. -/
theorem countMatrix_conj (f : PathMap G G) (x y : (G.collapse d hd).E) :
    (conj hd f).countMatrix x y = f.countMatrix x.1 y.1 +
      ((if G.src x.1 = G.finish d then 1 else 0) + (if G.tgt x.1 = G.finish d then 1 else 0)) *
        f.countMatrix d.1 y.1 := by
  have hc : ∀ z : G.E, (((collapseMap hd).comp f).emap z).countP (fun a => a.1 = y) =
      f.countMatrix z y.1 := by
    intro z
    change ((collapseMap hd).mapPath (f.emap z)).countP _ = _
    rw [collapseMap_mapPath, countP_colPath]; rfl
  unfold PathMap.countMatrix
  rw [conj_emap, PathMap.countP_mapPath]
  unfold liftEdge
  split_ifs <;> simp [hc, PathMap.countMatrix] <;> ring

/-! ### Connectivity and size -/

theorem connected (hG : G.Connected) : (G.collapse d hd).Connected := by
  intro u w
  obtain ⟨l, hl⟩ := hG u.1 w.1
  refine ⟨colPath hd l, ?_⟩
  have := isPath_colPath hd hl
  rwa [collapseV_val, collapseV_val] at this

theorem card_E : Fintype.card (G.collapse d hd).E + 1 = Fintype.card G.E := by
  change Fintype.card {e : G.E // e ≠ d.1} + 1 = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card G.E := Fintype.card_pos_iff.mpr ⟨d.1⟩
  omega

theorem card_V : Fintype.card (G.collapse d hd).V + 1 = Fintype.card G.V := by
  change Fintype.card {v : G.V // v ≠ G.finish d} + 1 = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card G.V := Fintype.card_pos_iff.mpr ⟨G.start d⟩
  omega

/-! ### Forests -/

lemma colPath_invRev (l : List G.Letter) :
    colPath hd (FreeGroup.invRev l) = FreeGroup.invRev (colPath hd l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Graph.invRev_cons, colPath_append, ih, colPath_cons hd a l, FreeGroup.invRev_append]
    congr 1
    simp [colPath, colLetter_flip]

lemma colPath_mapPath_lift (l : List (G.collapse d hd).Letter) :
    colPath hd ((liftMap hd).mapPath l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [PathMap.mapPath_cons, colPath_append, ih]
    rcases a with ⟨e, b⟩
    cases b
    · change colPath hd (FreeGroup.invRev (liftEdge hd e)) ++ l = _
      rw [colPath_invRev, colPath_liftEdge]; simp [FreeGroup.invRev]
    · change colPath hd (liftEdge hd e) ++ l = _
      rw [colPath_liftEdge]; rfl

lemma mem_liftEdge {e : (G.collapse d hd).E} {a : G.Letter} (ha : a ∈ liftEdge hd e) :
    a.1 = d.1 ∨ a.1 = e.1 := by
  unfold liftEdge at ha
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with (h | h) | h
  · split_ifs at h <;> simp at h
    left; rw [h]
  · right; rw [h]
  · split_ifs at h <;> simp at h
    left; rw [h]

/-- A set of edges containing `d.1` and spanning no cycle still spans no cycle after collapsing
`d`. -/
theorem noCycleIn {F : Set G.E} (hF : G.NoCycleIn F) (hdF : d.1 ∈ F) :
    (G.collapse d hd).NoCycleIn (Subtype.val ⁻¹' F) := by
  intro v l hl hred hne
  by_contra hall
  push Not at hall
  set L := (liftMap hd).mapPath l
  have hL : G.IsPath v.1 v.1 L := (liftMap hd).isPath_mapPath hl
  have hLF : ∀ a ∈ L, a.1 ∈ F := by
    intro a ha
    obtain ⟨b, hb, c, hc, hca⟩ := (liftMap hd).mem_mapPath ha
    rw [← hca]
    rcases mem_liftEdge hd hc with h | h
    · rw [h]; exact hdF
    · rw [h]; exact hall b hb
  by_cases hR : FreeGroup.reduce L = []
  · -- then `l` would be trivial in the free group
    have h1 : FreeGroup.mk L = 1 := by
      rw [← FreeGroup.reduce.self, hR]; rfl
    have h2 : FreeGroup.mk l = 1 := by
      have := (collapseMap hd).mk_mapPath L
      rw [collapseMap_mapPath, colPath_mapPath_lift, h1, map_one] at this
      exact this
    exact hne (FreeGroup_eq_nil_of_mk_eq_one hred h2)
  · obtain ⟨a, ha, haF⟩ := hF v.1 _ (Graph.isPath_reduce hL) (FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem) hR
    exact haF (hLF a ((FreeGroup.Red.sublist FreeGroup.reduce.red).subset ha))

/-- An `f`-invariant set of edges containing `d.1` stays invariant for the induced map. -/
theorem isInvariantSet {f : PathMap G G} {F : Set G.E} (hF : f.IsInvariantSet F) (hdF : d.1 ∈ F) :
    (conj hd f).IsInvariantSet (Subtype.val ⁻¹' F) := by
  intro e he a ha
  rw [conj_emap] at ha
  obtain ⟨b, hb, c, hc, hca⟩ := ((collapseMap hd).comp f).mem_mapPath ha
  change c ∈ (collapseMap hd).mapPath (f.emap b.1) at hc
  rw [collapseMap_mapPath] at hc
  obtain ⟨c', hc', hc'c⟩ := mem_colPath hd hc
  simp only [Set.mem_preimage, ← hca, ← hc'c]
  refine hF b.1 ?_ c' hc'
  rcases mem_liftEdge hd hb with h | h
  · rw [h]; exact hdF
  · rw [h]; exact he

end Collapse

end TrainTrack
