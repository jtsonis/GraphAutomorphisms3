import BestvinaHandel.Chain

/-!
# Existence of train track representatives (Bestvina–Handel, Theorem 1.7)

A turn `(x⁻¹, y)` (`x` followed by `y` in a path) is *legal* if no iterate of the direction map `Df`
identifies `x⁻¹` and `y`. If every turn inside every edge image is legal, then every iterate of every
edge is a path with only legal turns, hence reduced: the map is a train track. Otherwise some edge
image crosses an illegal turn `(x⁻¹, y)` with `Df^{m+1} x⁻¹ = Df^{m+1} y`; subdividing the edge at
that point gives a chain configuration (the new vertex has valence two, its two directions are sent
to `x⁻¹` and `y`, and it is never periodic), so the fold-chain argument (`chain`) lowers the Perron
root. With the descent of `exists_trainTrack_of_improve` this proves Theorem 1.7.

## Main results

* `GraphMap.isTrainTrack_of_legal`, `GraphMap.exists_illegal_turn`
* `improve`: a clean representative with Perron root `> 1` that is not a train track can be improved
* `exists_trainTrack`: **Theorem 1.7.** Every irreducible outer class has a clean train track
  representative (with all valences at least three)
-/

namespace TrainTrack

open PathMap Subdivision

namespace GraphMap

variable {G : Graph} (f : GraphMap G)

/-- The turn crossed by `x` followed by `y` is legal: no iterate of `Df` identifies `x⁻¹` and `y`
(for `m = 0`: `y ≠ x⁻¹`). -/
def Legal (x y : G.Letter) : Prop := ∀ m, f.Df^[m] (x.1, !x.2) ≠ f.Df^[m] y

variable {f}

lemma Legal.symm' {x y : G.Letter} (h : f.Legal x y) : f.Legal (y.1, !y.2) (x.1, !x.2) := by
  intro m hm
  have hy : ((y.1, !y.2).1, !(y.1, !y.2).2) = y := by simp
  rw [hy] at hm
  exact h m hm.symm

lemma isChain_legal_invRev {l : List G.Letter} (h : l.IsChain f.Legal) :
    (FreeGroup.invRev l).IsChain f.Legal := by
  unfold FreeGroup.invRev
  rw [List.isChain_reverse, List.isChain_map]
  exact h.imp fun _ _ hab => hab.symm'

lemma isChain_legal_letterImage (hleg : ∀ e, (f.emap e).IsChain f.Legal) (a : G.Letter) :
    (f.toPathMap.letterImage a).IsChain f.Legal := by
  unfold PathMap.letterImage
  split_ifs
  · exact hleg a.1
  · exact isChain_legal_invRev (hleg a.1)

lemma head?_letterImage (a : G.Letter) : (f.toPathMap.letterImage a).head? = some (f.Df a) := by
  obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons a
  rw [hl]
  rfl

lemma getLast?_letterImage (a : G.Letter) :
    (f.toPathMap.letterImage a).getLast? = some ((f.Df (a.1, !a.2)).1, !(f.Df (a.1, !a.2)).2) := by
  have h := f.toPathMap.letterImage_flip (a.1, !a.2)
  have ha : ((a.1, !a.2).1, !(a.1, !a.2).2) = a := by simp
  rw [ha] at h
  obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons (a.1, !a.2)
  rw [h, hl, Graph.invRev_cons]
  simp

/-- Images of paths with only legal turns have only legal turns, provided all turns inside edge
images are legal. -/
lemma isChain_legal_mapPath (hleg : ∀ e, (f.emap e).IsChain f.Legal) {w : List G.Letter}
    (hw : w.IsChain f.Legal) : (f.mapPath w).IsChain f.Legal := by
  change (w.flatMap f.toPathMap.letterImage).IsChain f.Legal
  rw [List.flatMap_def, List.isChain_flatten (by
    simp only [List.mem_map, not_exists, not_and]
    exact fun a _ => f.letterImage_ne_nil a)]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
    exact isChain_legal_letterImage hleg a
  · rw [List.isChain_map]
    refine hw.imp fun a b hab => ?_
    rw [getLast?_letterImage, head?_letterImage]
    simp only [Option.mem_def, Option.some.injEq]
    rintro _ rfl _ rfl m hm
    apply hab (m + 1)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simpa using hm

/-- If every turn inside every edge image is legal, then `f` is a train track. -/
theorem isTrainTrack_of_legal (hleg : ∀ e, (f.emap e).IsChain f.Legal) : f.IsTrainTrack := by
  intro k e
  have hk : (f.iterate k e).IsChain f.Legal := by
    induction k with
    | zero => exact List.isChain_singleton _
    | succ k ih => rw [iterate_succ]; exact isChain_legal_mapPath hleg ih
  refine hk.imp fun x y hxy h1 => ?_
  by_contra h2
  apply hxy 0
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  simp only at h1 h2
  subst h1
  cases x2 <;> cases y2 <;> simp_all

/-- A map that is not a train track has an illegal turn inside some edge image. -/
theorem exists_illegal_turn (hnt : ¬ f.IsTrainTrack) :
    ∃ (e : G.E) (l₁ l₂ : List G.Letter) (x y : G.Letter) (m : ℕ),
      f.emap e = l₁ ++ x :: y :: l₂ ∧ f.Df^[m + 1] (x.1, !x.2) = f.Df^[m + 1] y := by
  by_contra hall
  push Not at hall
  apply hnt
  refine isTrainTrack_of_legal fun e => List.isChain_iff_forall_rel_of_append_cons_cons.mpr ?_
  intro x y l₁ l₂ he m
  rcases m with _ | m
  · intro hxy
    have hred := f.isReduced e
    rw [he, FreeGroup.IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons] at hred
    have := hred rfl
    simp only [Function.iterate_zero_apply] at hxy
    rw [← hxy] at this
    have h2 := this rfl
    cases h : x.2 <;> simp [h] at h2
  · exact hall e l₁ l₂ x y m he

end GraphMap

variable {G₀ : Graph} {φ : PathMap G₀ G₀} {hφ : φ.IsIrreducibleClass} {k : ℕ}

/-- A subdivision of a clean representative is clean with the same Perron root, or the Perron root
can be lowered. -/
theorem IsCleanRep.subdivide_or (hk : 1 ≤ k) {G : Graph} {f : GraphMap G} (h : IsCleanRep φ k G f)
    {e : G.E} (p : f.SubdivisionPoint e) :
    (∃ h₁ : IsCleanRep φ k (G.subdivide e) (f.subdivide p), h₁.perron hφ = h.perron hφ) ∨
      Goal hφ k (h.perron hφ) := by
  have := h.nonempty
  have hirr := f.subdivide_irreducible p (h.irreducible hφ)
  have hpf : perronRoot (f.subdivide p).toPathMap.countMatrix hirr = h.perron hφ :=
    f.subdivide_perronRoot p (h.irreducible hφ) hirr
  rcases clean_or_lt hφ hk (f.subdivide p).toPathMap
      ((GraphMap.graphToPathHomotopyEquiv _).mp (f.subdivide_isHomotopyEquiv p h.he))
      (h.sameClass.trans (f.subdivide_sameOuterClass p)) (Graph.connected_subdivide e h.connected)
      (by simp only [Fintype.card_option]; have := h.euler; omega) hirr (f.subdivide p).ne_nil
    with ⟨hred, h₁⟩ | ⟨G', f', h', hlt⟩
  · exact Or.inl ⟨h₁, by rw [← hpf]; rfl⟩
  · exact Or.inr ⟨G', f', h', hpf ▸ hlt⟩

/-- **The improvement step.** A clean representative with Perron root `> 1` that is not a train
track can be replaced by a clean representative with smaller Perron root. -/
theorem improve (hk : 1 ≤ k) {G : Graph} {f : GraphMap G} (h : IsCleanRep φ k G f)
    (h1 : 1 < h.perron hφ) (hnt : ¬ f.IsTrainTrack) : Goal hφ k (h.perron hφ) := by
  obtain ⟨e, l₁, l₂, x, y, m, he, hxy⟩ := f.exists_illegal_turn hnt
  have he' : f.emap e = (l₁ ++ [x]) ++ (y :: l₂) := by simp [he]
  let p := GraphMap.SubdivisionPoint.ofSplit he' (by simp) (by simp)
  rcases h.subdivide_or hk p with ⟨h₁, hpf⟩ | hg
  swap
  · exact hg
  have hch : IsChain hφ k (h.perron hφ) (f.subdivide p) none (some e, false) (none, true) := by
    refine ⟨h₁, hpf, Graph.valence_subdivide_none G e, ?_, rfl, by simp, fun j => ?_⟩
    · simp [Graph.start]
    · rw [Function.iterate_succ_apply]
      change (f.subdivide p).vmap^[j] (some _) ≠ none
      rw [GraphMap.vmap_subdivide_iterate]
      simp
  have ha : (f.subdivide p).Df (some e, false) = dir e (x.1, !x.2) := by
    have hl : (f.subdivide p).toPathMap.letterImage (some e, false) =
        subPath e ((x.1, !x.2) :: FreeGroup.invRev l₁) := by
      have : FreeGroup.invRev (l₁ ++ [x]) = (x.1, !x.2) :: FreeGroup.invRev l₁ := by
        simp [FreeGroup.invRev]
      rw [← this, subPath_invRev]
      simp [PathMap.letterImage, GraphMap.toPathMap, GraphMap.subdivide_emap,
        GraphMap.SubdivisionPoint.word, p, GraphMap.SubdivisionPoint.ofSplit]
    obtain ⟨r, hr⟩ := subLetter_eq_dir_cons (e := e) (x.1, !x.2)
    unfold GraphMap.Df
    rw [hl, subPath_cons, hr]
    rfl
  have hb : (f.subdivide p).Df (none, true) = dir e y := by
    have hl : (f.subdivide p).toPathMap.letterImage (none, true) = subPath e (y :: l₂) := by
      simp [PathMap.letterImage, GraphMap.toPathMap, GraphMap.subdivide_emap,
        GraphMap.SubdivisionPoint.word, p, GraphMap.SubdivisionPoint.ofSplit]
    obtain ⟨r, hr⟩ := subLetter_eq_dir_cons (e := e) y
    unfold GraphMap.Df
    rw [hl, subPath_cons, hr]
    rfl
  have htr := f.transport_subdivide p (G.start x)
  refine chain hk h1 (m + 1 + 1) _ (f.subdivide p) none _ _ hch ?_
  rw [Function.iterate_succ_apply _ (m + 1) (some e, false),
    Function.iterate_succ_apply _ (m + 1) (none, true), ha, hb, htr.iterate, htr.iterate, hxy]

/-- **Bestvina–Handel, Theorem 1.7.** Every irreducible outer class (of a connected graph `G₀` of rank
`k + 1 ≥ 2`) has a clean representative that is a train track, with all valences at least three. -/
theorem exists_trainTrack (hφ : φ.IsIrreducibleClass) (hk : 1 ≤ k) (hhe : φ.IsHomotopyEquiv)
    (hG₀ : G₀.Connected) (heul : Fintype.card G₀.V + k = Fintype.card G₀.E) :
    ∃ (G : Graph) (f : GraphMap G) (_ : IsCleanRep φ k G f), (∀ v, 3 ≤ G.valence v) ∧
      f.IsTrainTrack :=
  exists_trainTrack_of_improve hφ hk (exists_cleanRep hk hhe hG₀ heul)
    fun _ _ h _ h1 hnt => improve hk h h1 hnt

/-- **Bestvina–Handel, Theorem 1.7** (topological form). Every irreducible outer class is
represented by a train track homotopy equivalence `f : G → G` with irreducible transition matrix, on
a connected graph without vertices of valence one or two. -/
theorem exists_irreducible_trainTrack (hφ : φ.IsIrreducibleClass) (hk : 1 ≤ k)
    (hhe : φ.IsHomotopyEquiv) (hG₀ : G₀.Connected)
    (heul : Fintype.card G₀.V + k = Fintype.card G₀.E) :
    ∃ (G : Graph) (f : GraphMap G), Nonempty G.E ∧ G.Connected ∧ (∀ v, 3 ≤ G.valence v) ∧
      f.IsHomotopyEquiv ∧ PathMap.SameOuterClass φ f.toPathMap ∧ f.IsTrainTrack ∧
      (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible := by
  obtain ⟨G, f, h, hval, htt⟩ := exists_trainTrack hφ hk hhe hG₀ heul
  exact ⟨G, f, h.nonempty, h.connected, hval, h.he, h.sameClass, htt, h.irreducible hφ⟩

/-- **Bestvina–Handel, Theorem 1.7** (minimality). A clean representative whose Perron root is
minimal among all clean representatives of the class is a train track. -/
theorem IsCleanRep.isTrainTrack_of_minimal (hk : 1 ≤ k) {G : Graph} {f : GraphMap G}
    (h : IsCleanRep φ k G f)
    (hmin : ∀ (G' : Graph) (f' : GraphMap G') (h' : IsCleanRep φ k G' f'), h.perron hφ ≤ h'.perron hφ) :
    f.IsTrainTrack := by
  by_contra hnt
  by_cases h1 : 1 < h.perron hφ
  · obtain ⟨G', f', h', hlt⟩ := improve hk h h1 hnt
    exact absurd (hmin G' f' h') (not_le.mpr hlt)
  · exact hnt (h.isTrainTrack_of_perron_le_one hφ (not_lt.mp h1))

/-! ## Perron root one: finite-order homeomorphisms -/

lemma Graph.exists_start_eq {G : Graph} [Nonempty G.E] (hG : G.Connected) (v : G.V) :
    ∃ a : G.Letter, G.start a = v := by
  obtain ⟨e⟩ := ‹Nonempty G.E›
  obtain ⟨l, hl⟩ := hG v (G.src e)
  rcases l with _ | ⟨a, l⟩
  · exact ⟨(e, true), by simp only [Graph.isPath_nil] at hl; simp [Graph.start, hl]⟩
  · exact ⟨a, hl.1⟩

/-- **Bestvina–Handel, Theorem 1.7** (`λ = 1`). A clean representative with Perron root at most one
is a finite-order graph automorphism: it sends edges to single edges, permutes the oriented edges and
the vertices, and some positive power of it is the identity. -/
theorem IsCleanRep.finiteOrder_of_perron_le_one {G : Graph} {f : GraphMap G}
    (h : IsCleanRep φ k G f) (h1 : h.perron hφ ≤ 1) :
    h.perron hφ = 1 ∧ (∀ e, (f.emap e).length = 1) ∧ Function.Bijective f.Df ∧
      Function.Bijective f.vmap ∧
      ∃ N, 0 < N ∧ (∀ e, f.iterate N e = [(e, true)]) ∧ ∀ v, f.vmap^[N] v = v := by
  have := h.nonempty
  have hpe : h.perron hφ = 1 := le_antisymm h1 (one_le_perronRoot _ _)
  have hlen : ∀ e, (f.emap e).length = 1 := fun e => by
    rw [← sum_countP_eq_length]
    exact rowSum_eq_one_of_perronRoot_le_one _ (h.irreducible hφ) h1 e
  have hD : ∀ a, f.toPathMap.letterImage a = [f.Df a] := fun a => by
    obtain ⟨l, hl⟩ := f.letterImage_eq_Df_cons a
    have hl1 : (f.toPathMap.letterImage a).length = 1 := by
      unfold PathMap.letterImage
      split_ifs
      · exact hlen a.1
      · simp [FreeGroup.invRev, GraphMap.toPathMap, hlen]
    rw [hl] at hl1 ⊢
    cases l with
    | nil => rfl
    | cons x l => simp at hl1
  have hflip : ∀ a : G.Letter, f.Df (a.1, !a.2) = ((f.Df a).1, !(f.Df a).2) := fun a => by
    have := f.toPathMap.letterImage_flip a
    rw [hD, hD] at this
    simpa [FreeGroup.invRev] using this
  -- the induced map on edges is onto (left Perron eigenvector)
  have hsurjE : ∀ j : G.E, ∃ i : G.E, (f.Df (i, true)).1 = j := by
    intro j
    obtain ⟨u, hu, hul⟩ := h.exists_left_eigen hφ
    by_contra hne
    push Not at hne
    have hM : ∀ i, f.transitionMatrix i j = 0 := fun i => by
      change (f.toPathMap.letterImage (i, true)).countP _ = 0
      rw [hD]
      simp [hne i]
    have := hul j
    simp only [hM, Nat.cast_zero, mul_zero, Finset.sum_const_zero, hpe, one_mul] at this
    exact (hu j).ne this
  have hsurj : Function.Surjective f.Df := by
    rintro ⟨j, s⟩
    obtain ⟨i, hi⟩ := hsurjE j
    by_cases hs : (f.Df (i, true)).2 = s
    · exact ⟨(i, true), Prod.ext hi hs⟩
    · refine ⟨(i, false), ?_⟩
      have := hflip (i, true)
      simp only [Bool.not_true] at this
      rw [this, hi]
      congr 1
      revert hs
      generalize (f.Df (i, true)).2 = t
      cases t <;> cases s <;> simp
  have hbij : Function.Bijective f.Df := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  -- finite order
  let σ : Equiv.Perm G.Letter := Equiv.ofBijective _ hbij
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  set N := orderOf σ
  have hN : 0 < N := hfin.orderOf_pos
  have hσN : ∀ a, f.Df^[N] a = a := fun a => by
    have : (σ ^ N) a = a := by rw [pow_orderOf_eq_one]; rfl
    rwa [Equiv.Perm.coe_pow] at this
  have hit : ∀ n e, f.iterate n e = [f.Df^[n] (e, true)] := fun n e => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [GraphMap.iterate_succ, ih, Function.iterate_succ_apply', ← hD]
      change (f.toPathMap.letterImage _) ++ [] = _
      rw [List.append_nil]
  have hvN : ∀ v, f.vmap^[N] v = v := fun v => by
    obtain ⟨a, rfl⟩ := Graph.exists_start_eq h.connected v
    rw [← GraphMap.start_Df_iterate, hσN]
  have hvbij : Function.Bijective f.vmap := by
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [hM] at hvN
    refine ⟨fun x y hxy => ?_, fun v => ⟨f.vmap^[M] v, ?_⟩⟩
    · rw [← hvN x, ← hvN y, Function.iterate_succ_apply, Function.iterate_succ_apply, hxy]
    · rw [← Function.iterate_succ_apply' f.vmap, hvN]
  exact ⟨hpe, hlen, hbij, hvbij, N, hN, fun e => by rw [hit, hσN], hvN⟩

end TrainTrack
