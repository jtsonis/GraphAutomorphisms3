import Preliminaries.GraphHomotopy
import PerronFrobenius.Irreducible

/-!
# Outer automorphism classes and irreducibility (Bestvina–Handel, §1)

A homotopy equivalence `f : G → G` of a graph determines an outer automorphism of `π₁ G`. We do not
name `π₁` or `Out(Fₙ)`: two self-maps `f : G → G` and `f' : G' → G'` *represent the same outer
class* (`SameOuterClass f f'`) if some homotopy equivalence `τ : G → G'` (a change of marking)
satisfies `τ ∘ f ≃ f' ∘ τ`.

A *topological representative* (Bestvina–Handel, p. 4) is a `GraphMap` (vertices to vertices,
edges to nonempty reduced paths) that is a homotopy equivalence. Following Bestvina–Handel (p. 5),
the class of `φ` is *irreducible* if every topological representative `f : G → G` of it, where `G`
has no valence-one vertices and no `f`-invariant forest, has an irreducible transition matrix.

## Main definitions

* `PathMap.SameOuterClass`
* `Graph.valence`, `Graph.IsForest`, `GraphMap.IsInvariant`
* `PathMap.IsIrreducibleClass`

## Main results

* `PathMap.SameOuterClass.refl`, `.symm`, `.trans`, `PathMap.SameOuterClass.of_homotopic`
* `PathMap.isIrreducibleClass_iff`: irreducibility depends only on the outer class
-/

namespace TrainTrack

namespace PathMap

variable {G G' G'' : Graph}

/-- `f : G → G` and `f' : G' → G'` represent the same outer class: there is a homotopy equivalence
`τ : G → G'` with `τ ∘ f ≃ f' ∘ τ`. -/
def SameOuterClass (f : PathMap G G) (f' : PathMap G' G') : Prop :=
  ∃ τ : PathMap G G', τ.IsHomotopyEquiv ∧ Homotopic (τ.comp f) (f'.comp τ)

namespace SameOuterClass

theorem refl (f : PathMap G G) : SameOuterClass f f :=
  ⟨id G, isHomotopyEquiv_id G, (homotopic_id_comp f).trans (homotopic_comp_id f).symm⟩

/-- Homotopic self-maps represent the same outer class. -/
theorem of_homotopic {f f' : PathMap G G} (h : Homotopic f f') : SameOuterClass f f' :=
  ⟨id G, isHomotopyEquiv_id G,
    ((homotopic_id_comp f).trans h).trans (homotopic_comp_id f').symm⟩

theorem symm {f : PathMap G G} {f' : PathMap G' G'} (h : SameOuterClass f f') :
    SameOuterClass f' f := by
  obtain ⟨τ, ⟨σ, hστ, hτσ⟩, hc⟩ := h
  refine ⟨σ, ⟨τ, hτσ, hστ⟩, ?_⟩
  -- `σ f' ≃ σ f' (τ σ) ≃ σ (f' τ) σ ≃ σ (τ f) σ ≃ (σ τ) f σ ≃ f σ`
  have h1 : Homotopic (σ.comp f') (σ.comp (f'.comp (τ.comp σ))) :=
    (Homotopic.comp ((homotopic_comp_id f').symm.trans (hτσ.symm.comp_left f'))
      (Homotopic.refl σ))
  have h2 : Homotopic (σ.comp (f'.comp (τ.comp σ))) (σ.comp ((f'.comp τ).comp σ)) :=
    (homotopic_comp_assoc f' τ σ).symm.comp_left σ
  have h3 : Homotopic (σ.comp ((f'.comp τ).comp σ)) (σ.comp ((τ.comp f).comp σ)) :=
    (hc.symm.comp_right σ).comp_left σ
  have h4 : Homotopic (σ.comp ((τ.comp f).comp σ)) ((σ.comp τ).comp (f.comp σ)) :=
    ((homotopic_comp_assoc τ f σ).comp_left σ).trans (homotopic_comp_assoc σ τ (f.comp σ)).symm
  have h5 : Homotopic ((σ.comp τ).comp (f.comp σ)) (f.comp σ) :=
    (hστ.comp_right (f.comp σ)).trans (homotopic_id_comp _)
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

theorem trans {f : PathMap G G} {f' : PathMap G' G'} {f'' : PathMap G'' G''}
    (h₁ : SameOuterClass f f') (h₂ : SameOuterClass f' f'') : SameOuterClass f f'' := by
  obtain ⟨τ, hτ, hc₁⟩ := h₁
  obtain ⟨ρ, hρ, hc₂⟩ := h₂
  refine ⟨ρ.comp τ, IsHomotopyEquiv.comp hτ hρ, ?_⟩
  -- `(ρ τ) f ≃ ρ (τ f) ≃ ρ (f' τ) ≃ (ρ f') τ ≃ (f'' ρ) τ ≃ f'' (ρ τ)`
  exact (homotopic_comp_assoc ρ τ f).trans ((hc₁.comp_left ρ).trans
    ((homotopic_comp_assoc ρ f' τ).symm.trans ((hc₂.comp_right τ).trans
      (homotopic_comp_assoc f'' ρ τ))))

/-- Conjugating by a homotopy equivalence `q` (with homotopy inverse `s`) does not change the outer
class: `f` and `q ∘ f ∘ s` represent the same outer class. -/
theorem conj {f : PathMap G G} {q : PathMap G G'} {s : PathMap G' G}
    (h₁ : Homotopic (s.comp q) (id G)) (h₂ : Homotopic (q.comp s) (id G')) :
    SameOuterClass f ((q.comp f).comp s) :=
  ⟨q, ⟨s, h₁, h₂⟩, ((homotopic_comp_assoc (q.comp f) s q).trans
    ((h₁.comp_left (q.comp f)).trans (homotopic_comp_id _))).symm⟩

/-- The outer class of a homotopy equivalence consists of homotopy equivalences. -/
theorem isHomotopyEquiv {f : PathMap G G} {f' : PathMap G' G'} (h : SameOuterClass f f')
    (hf : f.IsHomotopyEquiv) : f'.IsHomotopyEquiv := by
  obtain ⟨τ, hτ, hc⟩ := h
  obtain ⟨σ, hστ, hτσ⟩ := hτ
  have hE : ((τ.comp f).comp σ).IsHomotopyEquiv :=
    IsHomotopyEquiv.comp (IsHomotopyEquiv.symm hστ hτσ)
      (IsHomotopyEquiv.comp hf ⟨σ, hστ, hτσ⟩)
  -- `(τ f) σ ≃ (f' τ) σ ≃ f' (τ σ) ≃ f'`
  exact IsHomotopyEquiv.of_homotopic hE ((hc.comp_right σ).trans
    ((homotopic_comp_assoc f' τ σ).trans ((hτσ.comp_left f').trans (homotopic_comp_id f'))))

end SameOuterClass

end PathMap

/-! ## Valence, forests and invariant subgraphs -/

namespace Graph

variable (G : Graph)

/-- The valence of a vertex: the number of edge ends at it (a loop counts twice). -/
def valence (v : G.V) : ℕ :=
  (Finset.univ.filter fun e => G.src e = v).card + (Finset.univ.filter fun e => G.tgt e = v).card

/-- A set of edges is a (nontrivial) forest: it has at least one edge, and no nontrivial reduced
closed path runs entirely in it. -/
def IsForest (S : Set G.E) : Prop :=
  S.Nonempty ∧ ∀ (v : G.V) (l : List G.Letter), G.IsPath v v l → FreeGroup.IsReduced l →
    l ≠ [] → ∃ a ∈ l, a.1 ∉ S

end Graph

namespace GraphMap

variable {G : Graph}

/-- A set of edges is `f`-invariant: `f` maps each of its edges to a path within it. -/
def IsInvariant (f : GraphMap G) (S : Set G.E) : Prop := ∀ e ∈ S, ∀ a ∈ f.emap e, a.1 ∈ S

end GraphMap

/-! ## Irreducible outer classes -/

namespace PathMap

variable {G₀ G₁ : Graph}

/-- The outer class of `φ` is *irreducible* (Bestvina–Handel, p. 5): every topological
representative `f : G → G` of it (a `GraphMap` that is a homotopy equivalence in the same outer
class), where `G` has no valence-one vertices and no `f`-invariant forest, has an irreducible
transition matrix. -/
def IsIrreducibleClass (φ : PathMap G₀ G₀) : Prop :=
  ∀ (G : Graph) [Nonempty G.E] (f : GraphMap G), f.IsHomotopyEquiv →
    SameOuterClass φ f.toPathMap → (∀ v, G.valence v ≠ 1) →
    (∀ S : Set G.E, G.IsForest S → ¬ f.IsInvariant S) →
    (f.transitionMatrix.map (Nat.cast : ℕ → ℝ)).IsIrreducible

/-- Irreducibility depends only on the outer class. -/
theorem isIrreducibleClass_iff {φ : PathMap G₀ G₀} {ψ : PathMap G₁ G₁}
    (h : SameOuterClass φ ψ) : φ.IsIrreducibleClass ↔ ψ.IsIrreducibleClass :=
  ⟨fun hφ G _ f hf hc hv hF => hφ G f hf (h.trans hc) hv hF,
    fun hψ G _ f hf hc hv hF => hψ G f hf (h.symm.trans hc) hv hF⟩

end PathMap

end TrainTrack
