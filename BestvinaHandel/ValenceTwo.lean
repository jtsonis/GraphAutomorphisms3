import BestvinaHandel.Cleanup

/-!
# Valence-two homotopies and the Euler bound

A valence-two homotopy (Bestvina–Handel, Lemma 1.13) removes a valence-two vertex `v` by collapsing
one of its two edges; choosing the edge with the larger coordinate of the left Perron eigenvector
does not increase the Perron root. Repeating this (with cleanups) yields a clean representative
all of whose vertices have valence at least three, and then the number of edges is bounded by
`3k` where `k = |E| - |V|` (the Euler characteristic bound of p. 16).

## Main results

* `Graph.sum_valence`: `∑ᵥ valence v = 2 |E|`
* `Graph.card_E_le_of_valence`: `|E| ≤ 3k` when all valences are at least three
* `IsCleanRep.perron`: the Perron root of a clean representative of an irreducible class
* `cleanup_perron_le`: the Perron root after a cleanup is bounded by any left sub-eigenvalue
* `reduceValenceTwo`: a clean representative with all valences at least three and no larger
  Perron root
-/

namespace TrainTrack

open PathMap

namespace Graph

variable {G : Graph}

/-- The handshake lemma. -/
theorem sum_valence : ∑ v, G.valence v = 2 * Fintype.card G.E := by
  unfold valence
  rw [Finset.sum_add_distrib]
  have h1 := Finset.card_eq_sum_card_fiberwise (f := G.src) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have h2 := Finset.card_eq_sum_card_fiberwise (f := G.tgt) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [← h1, ← h2, Finset.card_univ]
  ring

/-- **Euler bound.** If every vertex has valence at least three and `|V| + k = |E|`, then
`|E| ≤ 3k`. -/
theorem card_E_le_of_valence {k : ℕ} (heul : Fintype.card G.V + k = Fintype.card G.E)
    (hval : ∀ v, 3 ≤ G.valence v) : Fintype.card G.E ≤ 3 * k := by
  have h := sum_valence (G := G)
  have : ∑ _v : G.V, 3 ≤ ∑ v, G.valence v := Finset.sum_le_sum fun v _ => hval v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  omega

/-- In a connected graph with an edge, every vertex has an edge at it. -/
lemma valence_pos (hG : G.Connected) [Nonempty G.E] (v : G.V) : 0 < G.valence v := by
  obtain e : G.E := Classical.arbitrary _
  have key : ∀ (l : List G.Letter) (u w : G.V), G.IsPath u w l → u ≠ w →
      ∃ x : G.E, G.src x = u ∨ G.tgt x = u := by
    intro l u w hl huw
    cases l with
    | nil => exact absurd hl huw
    | cons a l =>
      refine ⟨a.1, ?_⟩
      have := hl.1
      rcases a with ⟨x, b⟩
      cases b
      · right; simpa [Graph.start] using this
      · left; simpa [Graph.start] using this
  have hx : ∃ x : G.E, G.src x = v ∨ G.tgt x = v := by
    by_cases h : G.src e = v
    · exact ⟨e, Or.inl h⟩
    · obtain ⟨l, hl⟩ := hG v (G.src e)
      exact key l v _ hl (Ne.symm h)
  obtain ⟨x, hx | hx⟩ := hx
  · unfold valence
    have : 0 < (Finset.univ.filter fun e => G.src e = v).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    omega
  · unfold valence
    have : 0 < (Finset.univ.filter fun e => G.tgt e = v).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    omega

/-- At a valence-two vertex `v` of a connected graph with `|V| + k = |E|`, `k ≥ 1`, end two distinct
edges, neither a loop, and no other edge. -/
lemma exists_of_valence_eq_two (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k)
    (heul : Fintype.card G.V + k = Fintype.card G.E) {v : G.V} (hv : G.valence v = 2) :
    ∃ d₁ d₂ : G.Letter, d₁.1 ≠ d₂.1 ∧ G.finish d₁ = v ∧ G.finish d₂ = v ∧ G.start d₁ ≠ v ∧
      G.start d₂ ≠ v ∧ ∀ x : G.E, x ≠ d₁.1 → x ≠ d₂.1 → G.src x ≠ v ∧ G.tgt x ≠ v := by
  set s := Finset.univ.filter fun e => G.src e = v
  set t := Finset.univ.filter fun e => G.tgt e = v
  have hst : s.card + t.card = 2 := hv
  have mems : ∀ x, x ∈ s ↔ G.src x = v := fun x => by simp [s]
  have memt : ∀ x, x ∈ t ↔ G.tgt x = v := fun x => by simp [t]
  rcases (by omega : (s.card = 2 ∧ t.card = 0) ∨ (s.card = 1 ∧ t.card = 1) ∨
      (s.card = 0 ∧ t.card = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp h1
    rw [Finset.card_eq_zero] at h2
    have ht : ∀ x, G.tgt x ≠ v := fun x hx => by
      have := (memt x).mpr hx; rw [h2] at this; simp at this
    have ha : G.src a = v := (mems a).mp (by rw [hs]; simp)
    have hb : G.src b = v := (mems b).mp (by rw [hs]; simp)
    refine ⟨(a, false), (b, false), hab, by simpa [Graph.finish] using ha,
      by simpa [Graph.finish] using hb, by simpa [Graph.start] using ht a,
      by simpa [Graph.start] using ht b, fun x hxa hxb => ⟨fun hx => ?_, ht x⟩⟩
    have := (mems x).mpr hx
    rw [hs] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact hxa h
    · exact hxb h
  · obtain ⟨a, hs⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b, ht⟩ := Finset.card_eq_one.mp h2
    have ha : G.src a = v := (mems a).mp (by rw [hs]; simp)
    have hb : G.tgt b = v := (memt b).mp (by rw [ht]; simp)
    have hsx : ∀ x, G.src x = v → x = a := fun x hx => by
      have := (mems x).mpr hx; rw [hs] at this; simpa using this
    have htx : ∀ x, G.tgt x = v → x = b := fun x hx => by
      have := (memt x).mpr hx; rw [ht] at this; simpa using this
    by_cases hab : a = b
    · -- a loop at `v` is the only edge at `v`: then `G` is that loop, so `k = 0`
      exfalso
      subst hab
      have hstay : ∀ (l : List G.Letter) (w : G.V), G.IsPath v w l → w = v := by
        intro l
        induction l with
        | nil => intro w hl; exact hl.symm
        | cons x l ih =>
          intro w hl
          obtain ⟨h1, h2⟩ := hl
          have hx : x.1 = a := by
            rcases x with ⟨x, bx⟩
            cases bx
            · exact htx x (by simpa [Graph.start] using h1)
            · exact hsx x (by simpa [Graph.start] using h1)
          have : G.finish x = v := by
            rcases x with ⟨x, bx⟩
            simp only at hx; subst hx
            cases bx <;> simp [Graph.finish, ha, hb]
          rw [this] at h2
          exact ih w h2
      have hV : ∀ w, w = v := fun w => by
        obtain ⟨l, hl⟩ := hG v w
        exact hstay l w hl
      have hE : ∀ x, x = a := fun x => hsx x (hV _)
      have h1' : Fintype.card G.V = 1 := Fintype.card_eq_one_iff.mpr ⟨v, hV⟩
      have h2' : Fintype.card G.E = 1 := Fintype.card_eq_one_iff.mpr ⟨a, hE⟩
      omega
    · have hta : G.tgt a ≠ v := fun h => hab (htx a h)
      have hsb : G.src b ≠ v := fun h => hab (hsx b h).symm
      refine ⟨(a, false), (b, true), hab, by simpa [Graph.finish] using ha,
        by simpa [Graph.finish] using hb, by simpa [Graph.start] using hta,
        by simpa [Graph.start] using hsb, fun x hxa hxb => ⟨fun hx => hxa (hsx x hx),
          fun hx => hxb (htx x hx)⟩⟩
  · obtain ⟨a, b, hab, ht⟩ := Finset.card_eq_two.mp h2
    rw [Finset.card_eq_zero] at h1
    have hs : ∀ x, G.src x ≠ v := fun x hx => by
      have := (mems x).mpr hx; rw [h1] at this; simp at this
    have ha : G.tgt a = v := (memt a).mp (by rw [ht]; simp)
    have hb : G.tgt b = v := (memt b).mp (by rw [ht]; simp)
    refine ⟨(a, true), (b, true), hab, by simpa [Graph.finish] using ha,
      by simpa [Graph.finish] using hb, by simpa [Graph.start] using hs a,
      by simpa [Graph.start] using hs b, fun x hxa hxb => ⟨hs x, fun hx => ?_⟩⟩
    have := (memt x).mpr hx
    rw [ht] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact hxa h
    · exact hxb h

end Graph

variable {G₀ : Graph} {φ : PathMap G₀ G₀}

/-- The Perron root of a clean representative of an irreducible class. -/
noncomputable def IsCleanRep.perron (hφ : φ.IsIrreducibleClass) {k : ℕ} {G : Graph}
    {f : GraphMap G} (h : IsCleanRep φ k G f) : ℝ :=
  haveI := h.nonempty
  perronRoot f.transitionMatrix (h.irreducible hφ)

/-- The left Perron eigenvector. -/
lemma IsCleanRep.exists_left_eigen (hφ : φ.IsIrreducibleClass) {k : ℕ} {G : Graph}
    {f : GraphMap G} (h : IsCleanRep φ k G f) :
    ∃ u : G.E → ℝ, (∀ i, 0 < u i) ∧
      ∀ j, ∑ i, u i * f.transitionMatrix i j = h.perron hφ * u j := by
  have := h.nonempty
  obtain ⟨-, w, -, -, hw, -, hMw, -⟩ := perronRoot_spec f.transitionMatrix (h.irreducible hφ)
  refine ⟨w, hw, fun j => ?_⟩
  have := congrFun hMw j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Pi.smul_apply, smul_eq_mul] at this
  rw [IsCleanRep.perron, ← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The Perron root of a clean representative bounded by a principal submatrix is bounded by any
left sub-eigenvalue of the bigger matrix. -/
lemma perron_le_of_le_submatrix (hφ : φ.IsIrreducibleClass) {k : ℕ} {G G' : Graph}
    {f' : GraphMap G'} (h' : IsCleanRep φ k G' f') (M : Matrix G.E G.E ℕ) (ι : G'.E → G.E)
    (hι : Function.Injective ι) (hle : ∀ x y, f'.transitionMatrix x y ≤ M (ι x) (ι y))
    (u : G.E → ℝ) (hu : ∀ i, 0 < u i) (μ : ℝ) (hsub : ∀ j, ∑ i, u i * M i j ≤ μ * u j) :
    h'.perron hφ ≤ μ := by
  have := h'.nonempty
  refine perronRoot_le_of_left_subeigen _ _ (u ∘ ι) μ (fun i => (hu _).le)
    (fun h0 => (hu (ι (Classical.arbitrary _))).ne' (congrFun h0 _)) fun b => ?_
  calc ∑ a, (u ∘ ι) a * f'.transitionMatrix a b ≤ ∑ a, u (ι a) * M (ι a) (ι b) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hle a b)
          (hu _).le
    _ = ∑ i ∈ Finset.univ.map ⟨ι, hι⟩, u i * M i (ι b) := by simp
    _ ≤ ∑ i, u i * M i (ι b) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => mul_nonneg (hu i).le (Nat.cast_nonneg _)
    _ ≤ μ * (u ∘ ι) b := hsub _

/-- **Valence-two homotopies** (Bestvina–Handel, Lemma 1.13): a clean representative of an
irreducible class yields one with all valences at least three and no larger Perron root. -/
theorem reduceValenceTwo (hφ : φ.IsIrreducibleClass) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ∀ (G : Graph) (f : GraphMap G) (h : IsCleanRep φ k G f), Fintype.card G.E = n →
      ∃ (G' : Graph) (f' : GraphMap G') (h' : IsCleanRep φ k G' f'),
        (∀ v, 3 ≤ G'.valence v) ∧ h'.perron hφ ≤ h.perron hφ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G f h hn
  by_cases hval : ∀ v, 3 ≤ G.valence v
  · exact ⟨G, f, h, hval, le_rfl⟩
  push Not at hval
  obtain ⟨v, hv⟩ := hval
  have hv2 : G.valence v = 2 := by
    have := h.nonempty
    have := Graph.valence_pos h.connected v
    have := h.noValenceOne v
    omega
  obtain ⟨d₁, d₂, h12, hf1, hf2, hs1, hs2, hother⟩ :=
    Graph.exists_of_valence_eq_two h.connected hk h.euler hv2
  obtain ⟨u, hu, hueig⟩ := h.exists_left_eigen hφ
  -- collapse the edge `d` with the larger `u`-weight; `o` is the other one
  obtain ⟨d, o, hfd, hfo, hsd, hso, hdo, huo, hoth⟩ : ∃ d o : G.Letter, G.finish d = v ∧
      G.finish o = v ∧ G.start d ≠ v ∧ G.start o ≠ v ∧ o.1 ≠ d.1 ∧ u o.1 ≤ u d.1 ∧
      ∀ x : G.E, x ≠ d.1 → x ≠ o.1 → G.src x ≠ v ∧ G.tgt x ≠ v := by
    by_cases hle : u d₁.1 ≤ u d₂.1
    · exact ⟨d₂, d₁, hf2, hf1, hs2, hs1, h12, hle, fun x hx1 hx2 => hother x hx2 hx1⟩
    · exact ⟨d₁, d₂, hf1, hf2, hs1, hs2, Ne.symm h12, (not_le.mp hle).le, hother⟩
  have hd : G.start d ≠ G.finish d := by rw [hfd]; exact hsd
  set f₀ := Collapse.conj hd f.toPathMap
  have hcard := Collapse.card_E hd
  have hVcard := Collapse.card_V hd
  obtain ⟨G', f', ι, h', hinj, -, hle, -⟩ := cleanup (φ := φ) k hk _ (G.collapse d hd) f₀ ∅ rfl
    (Collapse.conj_isHomotopyEquiv hd ((f.graphToPathHomotopyEquiv).mp h.he))
    (h.sameClass.trans (Collapse.conj_sameOuterClass hd _)) (Collapse.connected hd h.connected)
    (by have := h.euler; omega) Graph.noCycleIn_empty (by simp [IsInvariantSet])
  have hcard' : Fintype.card G'.E < n := by
    have : Fintype.card G'.E ≤ Fintype.card (G.collapse d hd).E :=
      Fintype.card_le_of_injective ι hinj
    omega
  obtain ⟨G'', f'', h'', hval'', hle''⟩ := ih _ hcard' G' f' h' rfl
  refine ⟨G'', f'', h'', hval'', hle''.trans ?_⟩
  -- the left sub-eigenvector inequality for the collapsed map
  refine perron_le_of_le_submatrix hφ h' f₀.countMatrix ι hinj hle (fun x => u x.1)
    (fun x => hu _) _ fun y => ?_
  have hn : ∀ x : (G.collapse d hd).E,
      ((if G.src x.1 = G.finish d then 1 else 0) + (if G.tgt x.1 = G.finish d then 1 else 0) : ℕ) =
        if x.1 = o.1 then 1 else 0 := by
    intro x
    by_cases hxo : x.1 = o.1
    · rw [ite_eq_left hxo, hfd, hxo]
      rcases o with ⟨y, b⟩
      cases b
      · have h1 : G.src y = v := by simpa [Graph.finish] using hfo
        have h2 : G.tgt y ≠ v := by simpa [Graph.start] using hso
        simp [h1, h2]
      · have h1 : G.tgt y = v := by simpa [Graph.finish] using hfo
        have h2 : G.src y ≠ v := by simpa [Graph.start] using hso
        simp [h1, h2]
    · rw [ite_eq_right hxo, hfd]
      have := hoth x.1 x.2 hxo
      simp [this.1, this.2]
  simp only [f₀, Collapse.countMatrix_conj, hn]
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne
    (fun x : G.E => u x * f.transitionMatrix x y.1) d.1
  have hsplit2 := Fintype.sum_eq_add_sum_subtype_ne
    (fun x : {x : G.E // x ≠ d.1} => u x.1 * (if x.1 = o.1 then 1 else 0 : ℕ) *
      f.transitionMatrix d.1 y.1) ⟨o.1, hdo⟩
  have hzero : ∑ x : {x : {x : G.E // x ≠ d.1} // x ≠ ⟨o.1, hdo⟩},
      u x.1.1 * (if x.1.1 = o.1 then 1 else 0 : ℕ) * f.transitionMatrix d.1 y.1 = 0 :=
    Finset.sum_eq_zero fun x _ => by
      have : x.1.1 ≠ o.1 := fun h => x.2 (Subtype.ext h)
      simp [this]
  have heig := hueig y.1
  calc ∑ x : (G.collapse d hd).E, u x.1 *
        ((f.toPathMap.countMatrix x.1 y.1 + (if x.1 = o.1 then 1 else 0) *
          f.toPathMap.countMatrix d.1 y.1 : ℕ) : ℝ)
      = ∑ x : {x : G.E // x ≠ d.1}, u x.1 * f.transitionMatrix x.1 y.1 +
          ∑ x : {x : G.E // x ≠ d.1}, u x.1 * (if x.1 = o.1 then 1 else 0 : ℕ) *
            f.transitionMatrix d.1 y.1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast
        rw [GraphMap.transitionMatrix_eq_countMatrix]
        ring
    _ = ∑ x : {x : G.E // x ≠ d.1}, u x.1 * f.transitionMatrix x.1 y.1 +
          u o.1 * f.transitionMatrix d.1 y.1 := by
        rw [hsplit2, hzero]; simp
    _ ≤ ∑ x : {x : G.E // x ≠ d.1}, u x.1 * f.transitionMatrix x.1 y.1 +
          u d.1 * f.transitionMatrix d.1 y.1 := by
        gcongr
    _ = h.perron hφ * u y.1 := by
        rw [← heig, hsplit]; ring

end TrainTrack
