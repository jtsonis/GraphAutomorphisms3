# GraphAutomorphisms3

**Live page: https://jtsonis.github.io/GraphAutomorphisms3/**

## Jtsonis's Note

I hope that you enjoy or can make use of this tool. This is a niche problem in geometric group theory, an already niche field of math, but I have found it to be very intellectually stimulating. Its speed and precision is just remarkable, miles ahead from the prototypes I was working on the summer of 2026, and this is only the beginning. - jtsonis

## Claude's Summary

`index.html` is a single self-contained web page. You enter a finite connected graph Γ, and it computes
the **minimal stretch factor λ\*** of Γ: the least Perron root of the transition matrix of an
irreducible, expanding train-track map f : Γ → Γ that is a homotopy equivalence. It reports λ\*
exactly, counts the maps and transition matrices that attain it, and shows one such map. The `.lean`
files are a Lean 4 / Mathlib development. They prove the matrix facts the search relies on, and they
prove λ\* outright for seven families of graphs (roses, onions, K₄, bouquets, the barbells
`barbell1 n` = n(0-0) 0-1 n(1-1) and `barbell2 n` = n(0-0) 0-1 0-1 n(1-1), and the n-bracelets
2[0-1] 2[1-2] ⋯ 2[(n-1)-0] for n ≥ 3).

This README describes every part of `index.html`: the user interface, the cases settled without a
search, the exhaustive search and every pruning rule in it, the exact arithmetic, the parallel
scheduler, and the connection to the Lean files.

---

## Algorithmic Techniques and Optimizations

◆ **Exhaustive passes over caps, with exact arithmetic**: λ < 1, 1.05, 1.1, …; each pass is
complete below its cap, and every pruning decision is confirmed exactly (§5, §11).

◆ **Entry-sum bound (Ham–Song, `HamSongLemma.lean`)**: |M| − (n − 1) ≤ ρ(M)ⁿ caps the total
length of the edge images (§7.1).

◆ **Parity excess**: a row whose support has the wrong odd-degree vertices needs some entries ≥ 2
(a T-join), and that excess counts against the entry-sum bound (§7.2).

◆ **Reduced-path supports**: a reduced path cannot pass through a vertex of degree 1 in its
support, so every such vertex is an endpoint (§7.3).

◆ **Vertex-map constraint propagation**: arc consistency on the possible images of each vertex
(§7.4).

◆ **Irreducibility look-ahead**: fixed rows must reach unassigned rows; uncovered columns and source
components force further entries (§7.5).

◆ **Spectral pruning**: a partial matrix is entrywise ≤ every completion, so ρ(partial) ≥ c cuts the
subtree. This is decided by Collatz–Wielandt certificates and exact Bareiss elimination, with a
Schur-complement fast path and caching (§7.6–7.7).

◆ **Whole-node certificates**: one Collatz–Wielandt vector kills every completion of the last one,
two or three rows (§7.8).

◆ **Symmetry reduction**: one support pattern per orbit of Aut(Γ), with exact orbit weights
(§7.9).

◆ **Leaf tests**: mod-2 homology, exact path realisation, the train-track turn closure, and Stallings
folding for homotopy equivalence (§7.10, §9).

◆ **Proved cases**: roses, onions, K₄ and bouquets are answered from the Lean theorems, re-verified
on the user's graph (§4).

◆ **Probes and skipped passes**: a cheap search over small entry sums seeds each pass with a good
upper bound, and makes redundant passes unnecessary (§12).

◆ **Parallel search**: units and chunks across all cores, with the same result as the sequential
search (§13).

◆ **Proof techniques for closed forms**: unimodular abelianization, the vertex-collapse case split,
entry-sum classification, valence-two balance and collapse, folding, forbidden characteristic
polynomials, and potentials for train tracks (§17).

---

## Contents

1. [What the page computes](#1-what-the-page-computes)
2. [Using the page](#2-using-the-page)
3. [Conventions](#3-conventions)
4. [Cases settled without a search](#4-cases-settled-without-a-search)
5. [The exhaustive search: overall strategy](#5-the-exhaustive-search-overall-strategy)
6. [Stage 1: enumerating 0/1 row supports](#6-stage-1-enumerating-01-row-supports-rows)
7. [Pruning rules](#7-pruning-rules)
8. [Stage 2: entries (multiplicities)](#8-stage-2-entries-multiplicities-weights)
9. [Stage 3: leaves (vertex maps, paths, train track, homotopy equivalence)](#9-stage-3-leaves)
10. [Counting maps, and the threshold](#10-counting-maps-and-the-threshold)
11. [Exact arithmetic](#11-exact-arithmetic)
12. [Probes and skipped passes](#12-probes-and-skipped-passes)
13. [Parallel search](#13-parallel-search)
14. [Output and messages](#14-output-and-messages)
15. [The Lean files](#15-the-lean-files)
16. [Code map of `index.html`](#16-code-map-of-indexhtml)
17. [Proof techniques for closed forms](#17-proof-techniques-for-closed-forms)
18. [Conjectures: the generalized barbell](#18-conjectures-the-generalized-barbell)

---

## 1. What the page computes

A **valid map** is a graph map f : Γ → Γ: vertices go to vertices (the vertex map φ), and each edge
goes to a reduced edge path from φ(start) to φ(end). It must also be

* (a) a homotopy equivalence, so the induced map on π₁(Γ) ≅ F_r is an automorphism,
* (b) irreducible (the transition matrix M is irreducible) and expanding (ρ(M) > 1), and
* (c) a train-track map (every iterate f^k(e) is reduced).

Its stretch factor is ρ(M), where `M[i][j]` is the number of times f(e_i) crosses e_j in either
direction. The page finds

* **λ\*** = min ρ(M) over all valid maps, as an exact algebraic number: a certified decimal
  expansion, its minimal polynomial (with an irreducibility certificate when one is found), and the
  characteristic polynomial of an attaining matrix;
* the **number of valid maps** and the **number of distinct transition matrices** attaining λ\*;
* **one valid map attaining λ\***: its vertex map, edge images, induced automorphism of F_r and
  transition matrix.

Every step that decides the answer uses exact integer arithmetic (§11). Floating point is used
only to *propose* a pruning step; each proposal is then confirmed exactly.

## 2. Using the page

**Graph editor (left panel).**
* Click empty space to add a vertex. Click one vertex and then another (or the same one again, for
  a loop) to add an oriented edge. Drag a vertex to move it. Right-click (or shift-click) a vertex
  or an edge to delete it.
* The **edge list** text box is the same graph in text form: one `a-b` per edge, with vertices
  numbered from 0. Edge e_i is the i-th entry, oriented from a to b. Tokens may be separated by
  spaces, commas or semicolons. Vertex numbers above 63 are rejected.
* Editing the text updates the drawing. New vertices are placed on a circle, and if two vertices
  would overlap the whole drawing is laid out again. A vertex dropped on top of another one is put
  back where it was.
* **Examples…** loads a preset: the roses R₂ and R₃, the 3- and 4-onion, K₄, the barbell, a cycle
  and a tree. **Re-layout** places the vertices on a circle. **Clear** empties the graph.
* **Advanced** (red, at the right of that row) shows or hides a **vertex-map box**. Each non-empty
  line is one vertex map, written `a->b;` for every vertex a, e.g. `0->0;1->1;` or `0->1;1->0;`
  (spaces allowed, final `;` optional). The page checks each line against the current graph: every
  vertex mapped exactly once, and only to vertices of the graph. It then lists the maps or names
  the first error by line. Duplicate lines are ignored.
  While the box is open and not empty, **Compute λ\*** searches only maps whose vertex map is one
  of the lines (an invalid line blocks the run), and the result is the least stretch factor among
  those maps, not over all maps. A red box above the result says so. No theorem shortcut is applied,
  since the theorems of §4 are about all maps, so there is no "Proof in … on GitHub" banner.
  Instead, the exhaustive search runs and counts the maps attaining the minimum. The cases that
  rule out every map (tree, rank 1, barbell, a vertex of valence 1) still answer at once.
  Closing the box returns to the unrestricted search; the text is kept.
* The info line shows the number of vertices and edges, connectivity, and the rank r = E − V + 1
  (π₁ = F_r). It flags vertices of valence < 3 (valence counts edge ends, so a loop counts twice)
  and warns when there are more than 12 edges.

**Running.** **Compute λ\*** starts a Web Worker, so the page stays responsive. **Stop** terminates
it. If a pass had already finished, the page then reports what was certified ("no valid map has
stretch factor < CAP"). The timer shows elapsed time. The status line shows the current pass and live
counts: nodes, leaf matrices, irreducible train tracks, valid maps, and the best stretch so far. The
search log lists each pass's outcome. The search uses one helper worker per core
(`navigator.hardwareConcurrency`). Adding `?threads=N` to the URL overrides this; `?threads=1`
forces a single thread.

**Limits.** The exhaustive search accepts at most 16 edges and 16 vertices. Proved cases (§4) are
recognised for up to 30 edges and 30 vertices.

## 3. Conventions

* Edges are numbered e_0 … e_{n−1} in the order of the edge list; n = NE is the number of edges.
* A **letter** (oriented edge) is the integer `2e` (e forwards) or `2e + 1` (e backwards, written ē).
  `startOf` and `endOf` give its endpoints.
* **Transition matrix.** `M[i][j]` is the number of times f(e_i) crosses e_j, in either direction.
  Row i is the edge image of e_i, so its row sum is the length of f(e_i). This is the row convention
  of the Lean files. The page *displays* the transpose (column e_i is f(e_i)), which has the same
  Perron root.
* **Entry sum** |M| = Σ M[i][j] = total length of all edge images.
* The **support** of row i is the set S_i = {j : M[i][j] > 0}, stored as a bitmask.

## 4. Cases settled without a search

`run()` checks these in order before any enumeration:

| Case | Detection | Answer |
|---|---|---|
| Not connected | graph search | error message |
| Tree (r = 0) | E − V + 1 = 0 | λ\* = NaN: a reduced path in a finite tree has length ≤ its diameter, so nothing expands |
| Rank 1 | E − V + 1 = 1 | π₁ ≅ ℤ: every automorphism is ±1, so the stretch factor is 1; there is no expanding map |
| Rank-2 barbell | 2 vertices, a loop at each, one edge between them | the page states that it carries no irreducible expanding train-track homotopy equivalence (λ\* = NaN). There is no Lean proof of this in the repository. |
| A vertex of valence 1 | `leafVertex` | λ\* = NaN. The page shows the proof: a reduced path crosses the edge e at that vertex at most twice (only as its first or last edge), so (M^k)_{e′e} ≤ 2 for every k. An irreducible M with Perron eigenvalue λ > 1 and a positive left eigenvector w would give λ^k w_e ≤ 2Σw, which is impossible. |
| **Proved case** | `theoremCase` (skipped when the vertex-map box restricts the search, §2) | see below |

**Proved cases.** These graphs have a theorem in this repository giving λ\*:

| Graph | λ\* | Lean file |
|---|---|---|
| n-rose (1 vertex, n ≥ 3 loops) | largest root of xⁿ − x − 1 | `Proven Examples/RoseTheorem.lean` |
| n-onion (2 vertices, n ≥ 3 edges joining them, no loops) | largest root of xⁿ − 2x − 1 | `Proven Examples/OnionTheorem.lean` |
| K₄ (4 vertices, 6 edges, any labelling and orientation) | plastic number, root of x³ − x − 1 | `Proven Examples/Tetrahedron.lean` |
| m-bouquet (2 vertices, m ≥ 1 loops at one of them, two edges joining them) | largest root of xᵐ⁺¹ − x − 1 | `Proven Examples/Bouquet.lean` |
| barbell1 (2 vertices, k ≥ 2 loops at each, one edge joining them) | largest root of x²ᵏ⁺¹ − x²ᵏ − x² − 1 | `Proven Examples/Barbell1.lean` |
| barbell2 (2 vertices, k ≥ 1 loops at each, two edges joining them) | largest root of x²ᵏ⁺¹ − x²ᵏ − 1 | `Proven Examples/Barbell2.lean` |
| n-bracelet (n ≥ 4 vertices on a cycle, every cycle edge doubled, any labelling and orientation) | largest root of xⁿ − x − 1 | `Proven Examples/Bracelet.lean` |
| 3-bracelet (the triangle with every edge doubled) | largest root of x⁶ − x³ − x − 1 (≈ 1.2786) | `Proven Examples/Bracelet.lean` |

For these, `tryTheorem` takes the minimizing map from the Lean file (rose: eᵢ ↦ eᵢ₊₁, e_{n−1} ↦ e₀e₁;
onion: eᵢ ↦ eᵢ₊₁, e_{n−1} ↦ e₁ē₀e₁; K₄: the map `tetEmap` of `Tetrahedron.lean`; m-bouquet with loops
Lᵢ and stems S₀, S₁: both vertices ↦ the loop vertex, Lᵢ ↦ Lᵢ₊₁, L_{m−1} ↦ S₀S̄₁, S₀ ↦ L₀, S₁ ↦ f(L₀); barbell2 with loops Aᵢ at 0, Bᵢ at 1 and stems S₀, S₁ from 0 to 1: the
vertices swap, A₀ ↦ S̄₀S₁, Aᵢ ↦ Bᵢ, Bᵢ ↦ Aᵢ₊₁, B_{k−1} ↦ A₀, S₀ ↦ S̄₁, S₁ ↦ B₀S̄₀; barbell1 with loops Aᵢ at 0, Bᵢ at 1 and stem S from 0 to 1:
the vertices swap, Aᵢ ↦ Bᵢ, Bᵢ ↦ Aᵢ₊₁, B_{k−1} ↦ Ā₀SB₀S̄, S ↦ S̄A₀; n-bracelet with edges aᵢ, bᵢ
from i to i + 1: i ↦ i + 1, aᵢ ↦ aᵢ₊₁, bᵢ ↦ bᵢ₊₁, a_{n−1} ↦ b₀, b_{n−1} ↦ a₀a₁b̄₁; 3-bracelet: i ↦ −i, a₀ ↦ ā₂,
a₁ ↦ b̄₁, a₂ ↦ b̄₀, b₀ ↦ b̄₂, b₁ ↦ a₂a₀, b₂ ↦ a₁a₂). It transports the map to
the user's labelling and orientations. It then **re-verifies everything exactly on the user's
graph**: each image is a reduced path with the right endpoints, M is irreducible (search from every
edge), the map is a train track (`isTT`) and a homotopy equivalence (`stallingsFull`), and its Perron
root equals the theorem's root (exact comparison, §11) and is > 1. If any check fails, the page logs
a note and runs the exhaustive search instead. The result shows a "Proof in … on GitHub" box. Maps
are not counted in this case, and a button **Run the exhaustive search anyway** runs the search.

## 5. The exhaustive search: overall strategy

The search is organised in **passes**. Each pass is complete for one cap.

* **Caps.** `capList()` gives CAP = 1, 1.05, 1.1, …, 2 (steps of 0.05, as exact fractions), then
  2.25, 2.5, 3, 3.5, 4, 5, 6, 8, and then grows by about ×5/4 (up to 60 caps).
* **One pass.** The pass for CAP enumerates every candidate transition matrix of a valid map with
  ρ < CAP (with pruning, §7) and checks every surviving candidate completely (§9).
  * If it finds no valid map, the log line reads "λ < CAP: no valid map … — certified", and the next
    cap is tried.
  * If it finds one, the least stretch found is λ\*, because the previous pass certified that
    nothing lies below the previous cap. All maps attaining λ\* are counted in this same pass.
  * If even the largest cap yields nothing, the page reports "Gave up after the largest cap."
* **Threshold c.** Pruning uses a threshold c = a/b (BigInt fraction). It starts at c = CAP. When a
  valid map of stretch β is found, c is lowered to a dyadic rational just above β
  (`setThresholdFromBest`: (hi + 1)/2^K with β ∈ (lo/2^K, hi/2^K], K ≥ 24), and never above CAP.
  * A subtree is cut only when every completion has ρ ≥ c.
  * Since c > β ≥ λ\*, no map of stretch λ\* is ever cut.
* **Search tree.** Each pass searches a tree in three stages:
  1. **Row supports** (`rows`): the 0/1 support of each row of M, one row per depth, row 0 first.
     Most pruning happens here.
  2. **Entries** (`weights`): for a complete support pattern, the entries (multiplicities) on the
     support, starting at 1 and increasing.
  3. **Leaves** (`leaf`): for a complete matrix, every vertex map φ and every way to write each
     row as a reduced path with exactly those counts. Each resulting map is tested for the train-track
     property and homotopy equivalence.

## 6. Stage 1: enumerating 0/1 row supports (`rows`)

`supl` lists the candidate supports, sorted by size (then by bitmask). A support S is kept only if
some endpoint pair (u, w) passes the pair-mask test of §7.3: S must be connected, contain u and w,
and have every vertex of S-degree 1 equal to u or w. At depth i (rows 0 … i−1 fixed), `rows(i)`
tries each S in `supl` as the support of row i. For each S it applies, in order:

1. the entry-sum bounds (§7.1–7.2); since `supl` is sorted by size, the loop **breaks** at the first
   S that is too large,
2. the irreducibility constraints (§7.5),
3. the parity bound for row i with the parent's vertex domains (§7.2, early form),
4. once per node, the node-level certificates (§7.8): the whole node may be dead; at depth NE−2,
   S is also skipped if `twoRowDead` proved its class dead,
5. a cached ρ-decision for this pattern, if any, then the symmetry test (§7.9),
6. the ρ-pruning test for the leading (i+1)×(i+1) block (§7.6–7.7), whose result is cached,
7. the irreducibility look-ahead `anCandidate` combined with the entry-sum bound (§7.5),
8. at depth NE−2, `lastRowDead` (§7.8),
9. vertex-map propagation (§7.4) and the full parity bound for rows 0 … i (§7.2),

and then recurses into `rows(i + 1)`. At depth NE, the complete support pattern goes to Stage 2.

## 7. Pruning rules

Each rule below only removes matrices that no valid map with ρ < c can have. So no valid map is
lost, and counts and examples are exactly those of the unpruned search.

### 7.1 Entry-sum bound (Ham–Song)

**Ham–Song lemma** (`Ham_Song` in `HamSongLemma.lean`, after Lemma 3.1 of Ham & Song, *The
minimum dilatation of pseudo-Anosov 5-braids*). For every irreducible n×n ℕ-matrix M:
|M| − (n − 1) ≤ ρ(M)ⁿ.

So a map with ρ < c = a/b has |M| ≤ **SMAX** = n − 1 + ⌊(aⁿ − 1)/bⁿ⌋ (`setThreshold`). The search
keeps `curSum`, the support sizes of the fixed rows, and cuts as soon as

* curSum + |S| + (number of rows still unassigned) > SMAX, since every row has at least one entry;
  this is where the loop breaks;
* curSum + |S| + (number of columns not yet covered) > SMAX, since every column of an irreducible
  matrix needs an entry and only unassigned rows can supply it;
* curSum + |S| + `anCandidate`'s bound > SMAX (§7.5).

At the leaves, an entry sum ≤ NE means M is a permutation matrix, so ρ = 1: not expanding
(`card_succ_le_entrySum` in `TrainTrack.lean`: a valid matrix has entry sum ≥ n + 1).

### 7.2 Parity excess

Row i counts how often the path f(e_i), from u = φ(src e_i) to w = φ(tgt e_i), crosses each edge.
Take the multigraph with M[i][e] copies of each edge e. In it, exactly the vertices of {u} Δ {w}
have odd degree (none if u = w). Now let J be the set of edges e in the support S_i with M[i][e]
even. Then:

* The odd-degree vertices of J are oddM(S_i) Δ {u} Δ {w}, where oddM(S) is the set of odd-degree
  vertices of S itself.
* Each e ∈ J has M[i][e] ≥ 2.
* So **row sum ≥ |S_i| + tj(S_i, oddM(S_i) Δ {u} Δ {w})**. Here tj(S, T) is the least size of an
  edge set J ⊆ S whose odd-degree vertices are exactly T (a minimum T-join inside S).

**Implementation.**
* `buildPairMasks` tabulates tj for every S and every vertex set T by dynamic programming over the
  edges. It does this when NE + NV ≤ 22; otherwise the rule is off.
* `rowExcess(i, S)` takes, for each fixed row, the least tj over the pairs (u, w) that the vertex
  domains and pair masks still allow. It sums these over rows 0 … i. A row's value is copied from the
  parent when its two endpoint domains did not change.
* The node is cut when curSum + |S| + Σ excess + (lower bound for the unassigned rows) > SMAX.
* An **early form** checks row i alone, with the parent's domains, before the costlier tests
  (`exSum`, `exLo`, `exHi`: the range of the excess of S over all pairs).

**Example (3-onion `0-1 0-1 0-1`, pass λ < 1.6).** Here n = 3 and SMAX = 2 + ⌊(8³ − 1)/5³⌋ = 6.
Take the graph map with φ = id and

    e0 ↦ e0 ē1 e0      e1 ↦ e2      e2 ↦ e2 ē0 e2

Its support pattern {e0,e1}, {e2}, {e0,e2} has size 2 + 1 + 2 = 5 ≤ 6, so the support count alone
does not cut it. But the support {e0, e1} has both vertices of even degree, while a path from v0 to
v1 needs both of them odd. So one of e0, e1 is crossed at least twice: excess 1 (tj = 1). The same
holds for {e0, e2}. Hence every matrix with this support pattern has entry sum ≥ 5 + 2 = 7 > 6, so
ρ ≥ 1.6 by Ham–Song, and the rule cuts the pattern at the support stage. (Indeed ρ of this map's
matrix is the largest root of x(x − 2)² − 1, about 2.6.) Before this rule, such patterns were only
rejected after their entries had been enumerated.

### 7.3 Reduced-path supports (pair masks)

`pm[S·NV + u]` is the set of w such that a reduced edge path from u to w could cross exactly the
edges of S. The page requires

* S connected and containing u and w, and
* **every vertex x of S-degree 1 (one edge end of S at x; a loop counts twice) is u or w.**

A reduced path passing through such an x would enter it along its only edge e and leave along e
again, i.e. cross e and then ē, which is backtracking. The pair masks restrict the vertex map
(§7.4), the parity bound (§7.2), and the list of supports: a support with no admissible pair is
never tried. The condition is preserved by graph automorphisms, so the symmetry reduction (§7.9)
stays exact.

**Example (the graph `0-1 0-2 0-3 1-2 2-3 0-2 3-1 3-1 3-1`).** Take a map with φ = id and

    e3 (v1 → v2) ↦ ē0 e2 ē2 e1      (v1 → v0 → v3 → v0 → v2)

Its row support is {e0, e1, e2}, a star at v0 whose leaves v1, v2, v3 have S-degree 1. The support
is connected and contains v1 and v2. The parity is also consistent: the counts 1, 1, 2 make v1 and v2
odd and everything else even. So the older pair masks and the parity rule both accept it. But v3 has
S-degree 1 and is not an endpoint, and indeed the path backtracks there (e2 ē2). Under the new pair
masks, no endpoint pair at all admits this support: three degree-1 vertices cannot all be endpoints.
On this graph the rule took the final pass from about 46 million nodes to about 5 million.

### 7.4 Vertex-map constraint propagation

The vertex map φ is a constraint satisfaction problem. Each vertex v has a domain of possible images
φ(v), stored as a bitmask (`domAt[i]` at depth i). Each fixed row i requires
φ(tgt e_i) ∈ `pm[S_i·NV + φ(src e_i)]`; for a loop, φ(src) itself must be allowed.
`propagateInc` keeps the domains arc-consistent incrementally: only rows whose endpoint domains
changed are revised. It reaches the same greatest fixpoint as `propagate` from scratch. An empty
domain cuts the node. At the leaves, the same propagation also uses each row's exact parity
(`parityPairs`, §8).

### 7.5 Irreducibility constraints

M must be irreducible, so the digraph on rows (i → j when M[i][j] > 0) is strongly connected. The
search keeps the transitive closure of the digraph on the fixed rows, in both directions
(`anReach`, `anRB`), extending it by bordering in O(i) per row (`anPrepare`, `anCandidate`,
`anBorder`). It enforces:

* **Every fixed row reaches an unassigned row.** Invariant: on entering `rows(i)`, every row r < i
  reaches (through fixed rows) a row with an entry ≥ i. So it suffices that row i reaches a row
  with an entry > i, an O(1) test (`anOk`).
* **Look-ahead bound.** Every column needs an entry. Every *source* strongly connected component of
  the digraph on rows 0 … i must receive an entry from an unassigned row, since nothing else can
  enter it. Count one per uncovered column, plus one per source component containing no uncovered
  column. These entries lie in distinct columns, so the unassigned rows carry at least that many
  (`need`). This bound feeds the entry-sum test.
* **The last row** must meet every source component of the digraph on rows 0 … NE−2. Under the
  invariant above, this is exactly the condition for irreducibility.

### 7.6 Spectral pruning: ρ(partial) ≥ c

At depth i, rows i+1 … NE−1 are still zero and the fixed entries are at their least value 1. So the
partial matrix P is **entrywise ≤ every completion**, and it is block triangular: ρ(P) = ρ of its
leading (i+1)×(i+1) block. The Perron root is monotone in the entries. So if ρ(P) ≥ c, every
completion has ρ ≥ c and the subtree is cut. The decision is exact:

* **Proposal (floating point).** `rhoGeFloat` runs Gaussian elimination on cI − P. A pivot ≤ 1e−12
  proposes ρ ≥ c.
* **Confirmation 1: Collatz–Wielandt certificate** (`rhoGeCert`, `certBlock`, `intCert`). For each
  strongly connected block, power iteration gives an approximate Perron vector, rounded to an
  integer vector x ≥ 0, x ≠ 0. If b·(P x) ≥ a·x holds componentwise (checked exactly), then
  ρ(P) ≥ a/b, and every Q ≥ P also satisfies b·(Q x) ≥ a·x. (Pᵏx ≥ (a/b)ᵏx gives ‖Pᵏ‖ ≥ (a/b)ᵏ for
  all k.) The same principle appears in Lean as `le_perronRoot_of_le_mulVec` (`PerronFrobenius/Subinvariant.lean`).
* **Confirmation 2: exact elimination** (`rhoGeExact`). This is fraction-free (Bareiss) BigInt
  elimination of aI − bP. cI − P is a nonsingular M-matrix (ρ(P) < c) **iff** all its leading
  principal minors are positive. So a minor ≤ 0 proves ρ ≥ c.
* **Caching.** The decision for row i depends only on T = S restricted to columns ≤ i. It is cached
  per node (`decStamp`/`decVal`). A pattern containing an already-pruned pattern is pruned at once
  (`prunedT`, by monotonicity).

Monotonicity of the Perron root for irreducible matrices is `perronRootReal_mono`
(`PerronFrobenius/Basic.lean`) and `perronRoot_mono` (`PerronFrobenius/Irreducible.lean`). The partial matrices here are
reducible, so the page does not rely on those lemmas directly. Every cut is backed by one of the two
self-contained exact arguments above.

### 7.7 Schur-complement test (fast proposal for row i)

Fixed rows 0 … i−1 have B = c′I − P_{<i}, with c′ = c(1 + 2⁻¹²) slightly above c. If B is a
nonsingular M-matrix, let y = B⁻¹·(column i of the fixed rows) ≥ 0. Adding row i with pattern T keeps
ρ < c′ iff the Schur complement c′ − T_i − Σ_{k<i} T_k y_k is positive. So a candidate row costs
O(i) instead of a new elimination.

* **Proposal.** A prune is proposed when T_i + Σ T_k y_k ≥ c (up to 1e−12).
* **Confirmation.** x = (y, 1), scaled and rounded up to integers, is then tested as a
  Collatz–Wielandt vector. In exact arithmetic the fixed rows give (Px)_k = c′x_k > c·x_k, and this
  slack absorbs the rounding (`schurCert`, checked exactly once per node). Row i must satisfy
  b·(Px)_i ≥ a·x_i (`schurCertRow`, checked exactly). If either check fails, the exact test of §7.6
  is used.
* **Maintenance.** `schurSetup` computes W = B⁻¹·(columns i … NE−1) by elimination. Normally the
  parent supplies W for the child by the bordered inverse (`schurBorder`), in O(i) per column.

### 7.8 Whole-node certificates

These prove that **every** completion of a node has ρ ≥ c, killing the node at once.

* **Fixed rows alone** (`confirmRhoGe(i)`): when no Schur vector exists (the fixed rows are already
  at or above c), the exact test of §7.6 on the fixed rows.
* **Last row, all at once** (`schurCertAll`, depth NE−1). Every admissible last row S meets each
  source component C_j of the digraph on rows 0 … NE−2. With x = (y(c′), 1), this gives
  (P_S x)_{NE−1} ≥ Σ_j min_{k∈C_j} x_k. If that bound and the fixed rows pass the exact
  Collatz–Wielandt test, x certifies ρ ≥ c for every admissible last row.
* **`lastRowDead`** (depth NE−2) runs the same test for the child of a candidate S, using the child's
  Schur vector from the bordered inverse, without creating the child.
* **`twoRowDead`** (depth NE−2) proves, for each subset J of the source components that row i may
  miss, that all completions are dead. It uses the integer vectors x = 2ᵉ·X1 + p·X2 built from two
  Schur columns, with every inequality exact. The candidates S whose J is dead are skipped, and the
  whole node is skipped when all J are dead. Details are in the code comment above `twoRowDead`.
* **`threeRowDead`** (depth NE−3, at most two source components) covers all completions of the last
  three rows.
  * Any irreducible completion's three new rows must jointly enter every source component C_j and
    make a strongly connected digraph H on those three rows.
  * The minimal "feasible" patterns of which components and rows they reach depend only on m and
    the reach signature; `threeScen` enumerates them once per signature and memoises them.
  * For each minimal pattern, a damped power iteration finds a candidate vector. It is rounded to
    integers and checked exactly against a lower bound for each new row. A vector that passed is
    tried first on the next pattern.
  * If every pattern has a certificate, the node is dead. The proof is in the comment above
    `threeScen`.

### 7.9 Symmetry reduction

G is the group of edge permutations induced by the automorphisms of Γ (`buildSymmetry`,
`listAut`). Conjugating a map by an automorphism preserves every property searched for, and it
permutes M's rows and columns together.

* The search keeps only support patterns Z that are **lexicographically least in their G-orbit**
  (rows compared in order as bitmasks). A partial pattern is cut as soon as some σ already makes σZ
  smaller.
* At a full pattern, the stabiliser order gives the orbit size |G·Z| = |G|/|Stab Z| (`symW`). Each
  map and matrix found under Z counts |G·Z| times, so the totals are exact.
* **Large groups.** If G has more than 50,000 elements (or listing it takes more than 4 million
  steps), the search uses the subgroup H of automorphisms fixing e_0 … e_{k−1}, for the least k
  that makes H small enough. Lex-least in the H-orbit, counted |H|/|Stab_H Z| times, is exact for
  any group H, so the totals stay exact; only the pruning is weaker. The search details say when
  this happens. (Before, any group with more than 2000 elements switched the reduction off
  entirely. For `0-1 0-0 1-1 0-1 0-0 1-1 0-0 0-1 1-1 1-1 0-0`, whose group has order 6912, that made
  the λ < 1.15 pass about 83 million nodes instead of 67,000.)
* **Incremental test.** Row p of σZ is σ applied to row σ⁻¹(p) of Z, so it can be compared with
  row p of Z once rows p and σ⁻¹(p) are both fixed, at depth max(p, σ⁻¹(p)). Each undecided σ waits
  in a list for that depth (`symWE`, `symWP`, `symWU`), together with the first row p not yet compared.
  * At depth i, only the σ waiting at i are compared, for each candidate row S. σZ < Z cuts S.
    σZ > Z drops σ for this subtree. A σ that still agrees moves to the list for a later depth.
  * The σ waiting at depth NE are exactly the non-identity elements of Stab Z.
  * So the cost per candidate is the number of σ that can actually be decided there, not |G|.
  * **Quick drop.** Most σ waiting at depth i send row i to an earlier, fixed row p < i, and are
    decided by comparing σ(S) with Z_p. If S contains an edge e with σ(e) above the top bit of Z_p,
    then σ(S) > Z_p, so σ is dropped. When σ is pushed onto a list, the mask
    U = σ⁻¹{positions above the top bit of Z_p} is stored with it (`symWU`, from the table
    `symSuf`), and that case costs one test `S & U`. It changes no decision, only how fast it is
    reached. On the 11-edge graph above it cut the λ < 1.15 pass from 2.1 s to 0.8 s.
* **Vertex-map lists.** Conjugating f by an automorphism with vertex permutation π turns its vertex
  map φ into πφπ⁻¹. When the search is restricted to a list of vertex maps (§2), `listAut` keeps
  only the automorphisms whose π permutes the list (`permutesVmaps`). These form a subgroup, and so
  does their image in the edge permutations, so the orbit counting above stays exact. Check: on
  `0-1 0-1 0-1`, `0-0 0-1 0-1 1-1` and `0-1 1-2 2-0 0-0`, the searches for each single vertex map
  together give the unrestricted λ\* and its map count, and listing every vertex map gives the
  unrestricted result.

### 7.10 Mod-2 homology test (leaf matrices)

A homotopy equivalence induces an isomorphism on H₁(Γ; F₂) = Z₁(Γ; F₂), the cycle space. On
1-chains, f_# is M mod 2. So the images of a cycle basis (`cycMask`, from a spanning tree) must be
linearly independent over F₂ (`mod2Independent`). Over ℤ, the corresponding fact is
`GraphMap.cycles_bijOn` in `TrainTrack.lean`.

## 8. Stage 2: entries (multiplicities) (`weights`)

For a complete support pattern, the positions of nonzero entries are visited in order (`posI`,
`posJ`). Each entry starts at 1 and is incremented. The loop for a position stops when

* the entry sum exceeds SMAX, or
* `prune(NE)` shows ρ ≥ c, since increasing entries only increases ρ (§7.6).

When the last position of a row is reached, `parityPairs` restricts that row's endpoint pairs to
those matching the row's parity: exactly two odd vertices u, w force {φ(src), φ(tgt)} = {u, w}; no
odd vertex forces φ(src) = φ(tgt); any other count is impossible. Then `propagate` re-runs arc
consistency on all rows.

## 9. Stage 3: leaves

`leaf()` receives a complete matrix. It rejects it if the entry sum is ≤ NE or > SMAX, if ρ ≥ c, if
the mod-2 test fails, or if the vertex-map domains become empty. Then:

1. **Vertex maps** (`phis`): every φ in the propagated domains, consistent with every row's pair
   mask (`phiLeaf`). With a vertex-map list (§2) the leaf tries only the listed φ that lie in the
   domains. The domains then start from the union of the listed images at each vertex, not from all
   vertices (`vmDom`, used by `propagate` and as `domAt[0]`). That is a superset of what the listed
   maps use, so every domain-based prune stays sound.
2. **Paths** (`realizeRow`, `dfsPath`): for each edge, every reduced path from φ(src) to φ(tgt)
   crossing each edge exactly M[i][j] times (depth-first, never taking a letter followed by its
   inverse).
3. **Choices** (`combos`): every combination of one path per edge.
4. **Train track** (`isTT`): Df maps each direction to the first letter of its image (for a backwards
   letter, the inverse of the last letter of the image). Start with the turns taken inside the edge
   images, close the set under Df, and reject if a degenerate turn (a direction paired with itself)
   appears.
5. **Homotopy equivalence** (`generatorImages`, `stallingsFull`):
   * A spanning tree gives a free basis of π₁(Γ, v0), one generator per non-tree edge.
   * Each generator's image is read off the edge paths and freely reduced (up to one fixed
     conjugation).
   * Stallings folding of these words then checks that they generate all of F_r: the folded graph
     must be a single vertex with an edge for every generator.
   * A surjective endomorphism of F_r is an automorphism, since free groups are Hopfian.
6. **Valid map** (`onValid`): see §10.

## 10. Counting maps, and the threshold

* For each valid map, the Perron root of its matrix is computed exactly once per leaf matrix
  (`perronOf`, cached by characteristic polynomial).
* Maps with ρ ≥ CAP are ignored, since this pass is complete only below CAP.
* If ρ is smaller than the best so far, it becomes the new best: the counts restart, and the
  threshold c drops to just above it (§5).
* If ρ equals the best, the map is counted with weight `symW` (§7.9). The matrix is counted once per
  leaf matrix, also with weight `symW`.
* The first attaining map in search order is kept as the example.
* At the end (`finish`), λ\* is recomputed from the example's matrix. The page then computes its
  minimal polynomial and irreducibility certificate (§11) and reports everything.

## 11. Exact arithmetic

* **Polynomials over ℤ** (BigInt arrays, index = degree):
  * gcd, content and primitive part;
  * pseudo-division;
  * square-free part;
  * Sturm sequences (`makeSturm`, `signVar`).
* **Characteristic polynomial**: Faddeev–LeVerrier in BigInt (`charpoly`).
* **Algebraic numbers** (`makeAlg`): the largest real root of a square-free polynomial, isolated in
  a dyadic interval (lo/2^k, hi/2^k] that contains no other root, and refined by bisection with
  Sturm counts.
  * `cmpAlg` compares two of them exactly. It refines until the intervals separate; if they
    overlap, it tests whether the gcd of the two polynomials has a root in the overlap, which decides
    equality.
  * `algDecimal` prints a certified truncation to 15 digits, with "…" unless the value is exact.
* **Minimal polynomial** (`minimalFactor`):
  * Strip factors x, x − 1 and x + 1.
  * Compute numerical roots (Aberth iteration), group them into real linear and conjugate quadratic
    factors, and try products of these with the root ρ, in order of increasing degree.
  * A candidate g is accepted only if it has integer coefficients, divides the polynomial exactly,
    and has exactly one root in ρ's isolating interval (Sturm).
* **Irreducibility certificate** (`certifyIrreducible`):
  * Distinct-degree factorisation of g modulo up to 120 odd primes (< 5000) gives the possible
    degrees of a factor over ℚ, prime by prime.
  * If the intersection over all primes is {0, deg g}, then g is irreducible over ℚ. (Only tried
    for deg g ≤ 28.)
  * If not certified, the page says so ("irreducibility not certified").
* **Exact inequality tests** (`geExact`, `geExact3`, and the integer checks in the certificates)
  use double-precision products only below 2⁵³, where they are exact, and BigInt otherwise.

## 12. Probes and skipped passes

* **Probe** (`probeSeed`): before a pass, if the previous pass had at least 2000 nodes, the page runs
  the same search restricted to entry sum ≤ s, for s = NE + 1, NE + 2, … up to SMAX − 2, under a node
  budget.
  * Small entry sums are where small stretch factors live (Ham–Song), so this often finds λ\*
    quickly.
  * Any valid map it finds is genuine, with stretch β < CAP. The pass then starts from β (threshold
    just above β), which prunes far more.
  * Nothing else from the probe is kept.
* **Skipping a pass** (`seedPass`): if the probe for CAP finds nothing, the probe for the next cap
  CAP′ runs too. If that one finds a valid map of stretch β < CAP′, the pass for CAP is not run, and
  the log says so.
  * The pass for CAP′ started from β prunes at a threshold > β ≥ λ\*.
  * So it searches everything the pass for CAP would have searched, finds λ\*, and counts every map
    attaining it.
  * The second probe's messages are held back (`postBuf`) and shown only if its result is used.

## 13. Parallel search

With ≥ 2 threads and ≥ 6 edges, `runParallel` uses helper workers built from the same worker source.

* **Timed first attempt.** Each pass first runs on the main worker for up to twice the previous
  pass's time (120–300 ms), since small passes are faster unsplit. Its messages are held back
  meanwhile. Past the deadline, every node returns at once (`stopNow`), the partial run and its
  messages are discarded, and this pass and all later ones run in parallel.
* **Units and chunks.**
  * A shallow run of `rows` lists the nodes at the first depth with ≥ 128·P of them (at most NE − 3),
    in depth-first order. These are the **units**.
  * Helpers search runs of consecutive units (**chunks**). A chunk follows only the rows leading to
    its units, applies every test exactly as the sequential search does, and searches each unit's
    whole subtree.
  * Chunk sizes target about 20 ms of work each, and at most 1/(8P) of what is left.
* **Agreement with the sequential result.**
  * Each chunk starts from the best stretch known when it is handed out. Every threshold exceeds
    λ\*, so a chunk containing a map of stretch λ\* ends with best λ\* and counts all such maps in it.
  * λ\* is therefore the least best over all chunks. The counts are summed over the chunks with best
    λ\*, and the example comes from the earliest such chunk in depth-first order.
  * So the result is the one the sequential search gives.
* **Replacement and fallback.** A helper busy for 250 ms on a chunk whose starting best is more than
  2% above the current best is replaced, and its chunk is requeued and searched again from the
  start, so every unit is counted exactly once. If a helper fails, the search continues on one
  thread.

## 14. Output and messages

* **Log.**
  * Each pass is reported as certified, or as finding valid maps with λ ≈ … (each improvement
    printed).
  * Notes report skipped passes, failed verifications and parallel fallback.
* **Result.**
  * λ\* (certified decimals), its minimal polynomial, and the number of maps and matrices attaining
    it.
  * A map attaining it: the vertex map and edge images (ē = reversed), the spanning tree and free
    basis, and the induced automorphism of F_r (generators a, b, c, …; images up to one fixed
    conjugation).
  * The transition matrix (column e_i = f(e_i)) and its characteristic polynomial.
* **Search details** (collapsed): the final pass's nodes, leaf matrices, irreducible train tracks
  and valid maps, and the totals over all passes. If Γ has symmetry, it also gives the group order
  and notes that the node, leaf and map counts in that paragraph are for the symmetry-reduced search.
* **Errors** (a disconnected graph, too many edges or vertices, an internal error or a worker
  crash) are shown in place of the result.
* **Status line during the search**: the counts of nodes, leaf matrices, irreducible train tracks
  (maps passing `isTT`) and valid maps (also passing `stallingsFull`) across all passes.

## 15. The Lean files

Build with `lake build` (toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`; see
`lakefile.toml`). The proofs use no `sorry` and no axioms beyond Lean's standard ones.

The files are grouped by source:

* `PerronFrobenius/`: the classical theory of nonnegative matrices (Perron, Frobenius,
  Collatz–Wielandt), stated for real and for ℕ-matrices.
* `Preliminaries/`: general background used throughout (graphs, train tracks, homotopy, outer
  automorphisms, Ham–Song, polynomial roots).
* `BestvinaHandel/`: Bestvina–Handel, *Train tracks and automorphisms of free groups* (1992).
* `Proven Examples/`: closed-form minimal stretch factors of specific graphs.

| File | Contents | Used by the page |
|---|---|---|
| `PerronFrobenius/Basic.lean` | Perron–Frobenius for irreducible real matrices (`perron_frobenius`, `perron_frobenius_nat`), eigenvector uniqueness, and monotonicity of the Perron root `perronRootReal_mono` | background for §7.6 |
| `PerronFrobenius/Irreducible.lean` | API for irreducible ℕ-matrices: `perronRoot`, `isIrreducible_nat_iff` (walk characterisation), `isIrreducible_nat_iff_transGen` (strong connectivity), `perronRoot_mono` | background for §7.6 |
| `PerronFrobenius/Finite.lean` | Finitely many Perron roots below any bound for irreducible ℕ-matrices of a given size (`finite_perronRoots_card`) | not used (Bestvina–Handel groundwork) |
| `PerronFrobenius/Collapse.lean` | Bounded column differences in every power force equal left-eigenvector weights (`left_eigen_eq_of_bounded_diff`); collapsing an index (`collapseMatrix`) keeps a left eigenvector and the Perron root (`perronRoot_collapseMatrix`) | not used |
| `PerronFrobenius/Subinvariant.lean` | Collatz–Wielandt lower bound: a nonnegative nonzero `x` with `μ x ≤ A x` gives `μ ≤ perronRoot A` (`le_perronRoot_of_le_mulVec`) | certificate principle (§7.6) |
| `PerronFrobenius/Walks.lean` | Test vectors built from walks through non-root vertices (`Walks.walkVec`): `μ u ≤ A u` holds automatically off the roots (`walkVec_le_mulVec`), so a lower bound reduces to the root rows (`le_perronRoot_of_walks`); shortest walks (`exists_short_goodWalk`) | barbell lower bound (§18) |
| `PerronFrobenius/TwoRoots.lean` | Two-root lower bound `le_perronRoot_two_roots`: if the two root rows have an odd number of root entries, every other row an even number, and a row with exactly two equal root entries has a non-root entry, then ρ ≥ μ with μ^(N−2)(μ − 1) = 1 | barbell lower bound (§18) |
| `Preliminaries/HamSongLemma.lean` | **`Ham_Song`**: \|M\| − (n − 1) ≤ ρ(M)ⁿ for irreducible ℕ-matrices | **SMAX** (§7.1), probes (§12) |
| `Preliminaries/TrainTrack.lean` | Graphs, edge paths, graph maps, transition and signed matrices, train tracks, homotopy equivalences; `card_succ_le_entrySum` (entry sum ≥ n + 1); `GraphMap.cycles_bijOn` (bijection on cycle space) | entry sum > NE (§7.1), mod-2 test (§7.10) |
| `Preliminaries/OuterAutomorphism.lean` | Outer automorphism groups `OuterAut G = Aut(G)/Inn(G)` and `Out(Fₙ)` (`OutFn n`): the quotient API, the action on conjugacy classes, and the homomorphism `Out(Fₙ) → GL(n, ℤ)` (`OutFn.toGL`); `Out(Fₙ)` is nontrivial for `n ≥ 1` | not used |
| `Preliminaries/GraphHomotopy.lean` | Maps between graphs (`PathMap`), homotopy of maps, homotopy equivalences; `GraphMap.graphToPathHomotopyEquiv` | not used (Bestvina–Handel groundwork) |
| `BestvinaHandel/Marking.lean` | Same outer class via a change of marking (`PathMap.SameOuterClass`), valence, forests, invariant subgraphs, irreducible outer classes (`PathMap.IsIrreducibleClass`) | not used (Bestvina–Handel) |
| `BestvinaHandel/Subdivision.lean` | Subdividing an edge at a point mapped to a vertex (Lemma 1.10): same outer class, homotopy equivalence, irreducibility and Perron root preserved, valences | not used (Bestvina–Handel) |
| `BestvinaHandel/Collapse.lean` | Collapsing a non-loop edge: the collapsed graph, the collapse as a homotopy equivalence, the induced map and its transition matrix, connectivity, invariant forests | not used (Bestvina–Handel) |
| `BestvinaHandel/Cleanup.lean` | Tightening, collapsing pretrivial edges, valence-one homotopies and invariant-forest collapses (`cleanup`), with the transition matrix bounded by a principal submatrix (for Lemmas 1.11, 1.15); clean representatives of irreducible classes are irreducible | not used (Bestvina–Handel) |
| `BestvinaHandel/ValenceTwo.lean` | Valence-two homotopies (Lemma 1.13, `reduceValenceTwo`), the handshake lemma and the Euler bound \|E\| ≤ 3k | not used (Bestvina–Handel) |
| `BestvinaHandel/ValenceTwoWeights.lean` | Valence-two vertices of train track maps: a reduced path crosses the two edges at a valence-two vertex equally often up to two (`abs_crossDiff_le_two`), so the left Perron eigenvector gives them equal weight (`IsIrreducibleTrainTrack.weights_eq`) and collapsing one into the other keeps the stretch factor (`perronRoot_collapse`) | not used (Bestvina–Handel) |
| `BestvinaHandel/Descent.lean` | The descent on the Perron root: finitely many Perron roots of clean representatives with valences ≥ 3, a minimal one, and train tracks when the Perron root is at most one (`exists_trainTrack_of_improve`) | not used (Bestvina–Handel) |
| `BestvinaHandel/Fold.lean` | Folding two edges with equal images (Lemma 1.15) as a slide followed by a collapse: the folded map is clean with the same Perron root, or a cleanup lowers it (`fold_clean_or_lt`) | not used (Bestvina–Handel) |
| `BestvinaHandel/Potential.lean` | Legal turns from a potential: if `Df` acts on a function of the directions by an injective shift, a turn whose two directions have different values is legal (`GraphMap.legal_of_potential`, `GraphMap.isTrainTrack_of_potential`) | not used |
| `BestvinaHandel/Directions.lean` | The direction map `Df`, chain configurations (a valence-two vertex with an illegal turn) and their transport under subdivision and folding (`IsChain.subdivide`, `IsChain.fold`) | not used (Bestvina–Handel) |
| `BestvinaHandel/Chain.lean` | The fold-chain argument of Theorem 1.7: cutting images by subdivision, lengthening when the Perron root exceeds one, and folding a chain configuration down to a lower Perron root (`chain`) | not used (Bestvina–Handel) |
| `BestvinaHandel/Existence.lean` | **Bestvina–Handel Theorem 1.7**: legal turns, an illegal turn inside an edge image when the map is not a train track, the improvement step, and the existence of a train track representative of every irreducible outer class (`exists_trainTrack`, `exists_irreducible_trainTrack`); clean representatives of minimal Perron root are train tracks (`IsCleanRep.isTrainTrack_of_minimal`), and Perron root one gives a finite-order graph automorphism (`IsCleanRep.finiteOrder_of_perron_le_one`) | not used (Bestvina–Handel) |
| `Preliminaries/TrainTrackTransition.lean` | `IsTrainTrackTransition`: matrices of irreducible expanding train-track maps | the matrix-level statement of the problem |
| `Preliminaries/RootsAndPolynomials.lean` | Lemmas on xⁿ − x − 1 and xⁿ − x^k − 1 | rose theorem |
| `Proven Examples/RoseTheorem.lean` | n-rose (n ≥ 3): λ\* = largest root of xⁿ − x − 1 (`rose_theorem`, `rose_minimal_perron_root`) | proved case (§4) |
| `Proven Examples/OnionTheorem.lean` | n-onion (n ≥ 3): λ\* = largest root of xⁿ − 2x − 1 (`onion_theorem`, `onion_min_stretchFactor`) | proved case (§4) |
| `Proven Examples/Tetrahedron.lean` | K₄: λ\* = plastic number (`tet_plastic_le_stretchFactor`), with a kernel-checked finite enumeration for entry sums 7–10 and Ham–Song above | proved case (§4), certificate principle (§7.6) |
| `Proven Examples/Bouquet.lean` | n-bouquet (n loops at one vertex and two edges to a second vertex, n ≥ 1): λ\* = the root > 1 of xⁿ⁺¹ − x − 1, the rose root of rank n + 1 (`bouquet_min_stretchFactor`). The lower bound collapses one of the two edges (a valence-two homotopy) and applies the rose theorem; the optimal map sends both vertices to 0 | proved case (§4) |
| `Proven Examples/Barbell.lean` | Upper bounds for the balanced barbells (§18): `barbell1 n` = n(0-0) 0-1 n(1-1) (n ≥ 2) has an irreducible train track map with stretch factor the root > 1 of x^(2n+1) − x^(2n) − x² − 1 (`barbell1_upper`), and `barbell2 n` = n(0-0) 0-1 0-1 n(1-1) (n ≥ 1) one with the root > 1 of x^(2n+1) − x^(2n) − 1 (`barbell2_upper`). The lower bounds are in `Barbell1.lean` and `Barbell2.lean` | proved cases (§4), via `Barbell1.lean` and `Barbell2.lean` |
| `Proven Examples/Barbell2.lean` | `barbell2 n` (n ≥ 1): λ\* = the root > 1 of x^(2n+1) − x^(2n) − 1 (`barbell2_min_stretchFactor`). Lower bound: a vertex permutation gives the parity pattern of `le_perronRoot_two_roots`; a vertex collapse gives entry sum ≥ 4n + 3 by a rank count on H₁ (`card_stemRows`), then Ham–Song (n ≥ 2) or an explicit test vector (n = 1) | proved case (§4) |
| `Proven Examples/Barbell1.lean` | `barbell1 n` (n ≥ 2): λ\* = the root > 1 of x^(2n+1) − x^(2n) − x² − 1 (`barbell1_min_stretchFactor`). The lower bound splits on the vertex map into the three files below | proved case (§4) |
| `Proven Examples/Barbell1/Swap.lean` | `barbell1_lower_swap`: the vertices swap. A walk test vector whose roots are the stem and the loops whose image crosses the stem; it is the Perron eigenvector of the optimal map, so the bound is tight. When only one loop crosses the stem, a rank count on H₁ supplies a second letter in its image | proved case (§18) |
| `Proven Examples/Barbell1/Identity.lean` | `barbell1_lower_id`: both vertices fixed. A walk test vector with the single root S gives λ ≥ the root of xⁿ(x − 1) = 2 | proved case (§18) |
| `Proven Examples/Barbell1/Collapse.lean` | `barbell1_lower_collapse`: both vertices go to one vertex. A rank count on H₁ finds n rows crossing the stem twice; a ball-counting walk bound (n ≥ 3) or two explicit test vectors (n = 2) finish | proved case (§18) |
| `Proven Examples/Bracelet.lean` | n-bracelet 2[0-1] 2[1-2] ⋯ 2[(n-1)-0] (n ≥ 4): λ\* = the root > 1 of xⁿ − x − 1 (`bracelet_min_stretchFactor`); the 3-bracelet: λ\* = the root > 1 of x⁶ − x³ − x − 1, ≈ 1.2786 (`bracelet3_min_stretchFactor`) | proved case (§4) |
| `Proven Examples/Bracelet/Upper.lean` | `bracelet_upper` (n ≥ 3): the rotation i ↦ i + 1, aᵢ ↦ aᵢ₊₁, bᵢ ↦ bᵢ₊₁, a_{n−1} ↦ b₀, b_{n−1} ↦ a₀a₁b̄₁. Explicit inverse, a phase in ℤ/2n for the train track property, a Hamiltonian cycle, and the eigenvector aᵢ ↦ λ^i, bᵢ ↦ λ^(n+i) | proved case (§4) |
| `Proven Examples/Bracelet/Three.lean` | The 3-bracelet. Optimal map i ↦ −i, a₀ ↦ ā₂, a₁ ↦ b̄₁, a₂ ↦ b̄₀, b₀ ↦ b̄₂, b₁ ↦ a₂a₀, b₂ ↦ a₁a₂ (explicit inverse, legal turns, Hamiltonian cycle, eigenvector (λ², λ + 1, λ³, λ⁴, λ² + λ, λ⁵)). Lower bound: Ham–Song for entry sum ≥ 10, and a kernel-checked enumeration of the 340 608 candidates with entry sum ≤ 9, as for K₄, with a mod-2 homotopy-equivalence certificate (§17) | proved case (§4) |
| `Proven Examples/Bracelet/Three/Check0.lean` … `Check3.lean` | The kernel checks of the 3-bracelet enumeration: one theorem `seg_abc_j` per segment of (a₀, a₁)-image pairs for the vertex map i ↦ (a, b, c), 111 segments in four files, chained by imports so that they build one at a time (§17) | proved case (§4) |
| `Proven Examples/Bracelet/Three/Lower.lean` | `bracelet3_lower`: assembles the segments into `checkPhi` for all 27 vertex maps, reads a map's images off the enumeration (`leaf3`), and applies Ham–Song for entry sum ≥ 10 | proved case (§4) |
| `Proven Examples/Bracelet/Lower.lean` | `bracelet_lower` (n ≥ 4): Ham–Song above entry sum 2n + 3; below it a winding count leaves one bad pair, H₁ injectivity forces a rotation of the good pairs, a determinant on H₁ fixes the shape of the bad pair's images, and a depth test vector finishes (§17) | proved case (§4) |

**What is and is not formalised.** The Lean files prove the matrix inequalities (Ham–Song,
Perron–Frobenius, monotonicity, Collatz–Wielandt lower bounds) and the closed-form results (rose,
onion, K₄, the n-bouquet, `barbell1 n`, `barbell2 n` and the n-bracelet for n ≥ 3; the page uses all
seven).
The JavaScript search itself (its enumeration and pruning rules §7.2–7.9, folding, and exact
algebraic-number arithmetic) is not formalised. Its correctness rests on the arguments given in this
README and in the code comments, and every pruning decision is confirmed with exact integer
arithmetic at run time.

## 16. Code map of `index.html`

| Lines (approx.) | Part |
|---|---|
| 1–104 | HTML and CSS: editor panel, result panel |
| 106–139 | Comment: what is searched and the algorithm outline |
| 140–480 | Worker: BigInt polynomials, Sturm sequences, algebraic numbers, characteristic polynomial, minimal polynomial, irreducibility certificate |
| 481–527 | Search state; `setThreshold` (Ham–Song SMAX) |
| 528–634 | ρ ≥ c tests: `rhoGeFloat`, `rhoGeCert`/`certBlock`/`intCert`, `rhoGeExact`, `prune`, `confirmRhoGe` |
| 635–719 | Irreducibility closure `anPrepare`/`anCandidate`/`anBorder`; `propagateInc` |
| 720–854 | Schur complement: `schurCert`, `schurCertRow`, `certRows`, `schurCertAll`, `geExact`, `schurSetup`, `schurBorder`, `lastRowDead` |
| 855–1050 | `threeScen`, `geExact3`, `threeAtoms`, `threeAtomsI`, `threeRowDead` |
| 1051–1127 | `twoRowDead`, `mod2Independent` |
| 1128–1294 | Progress, `propagate`, `parityPairs`, `realizeRow`/`dfsPath`, `isTT`, free groups and `stallingsFull` |
| 1295–1476 | `rows` (Stage 1), `rowExcess` |
| 1477–1595 | `weights`, `leaf`, `phis`, `combos`, `perronOf`, `onValid`, `setThresholdFromBest`, `setupGraph` |
| 1596–1667 | `buildPairMasks` (pair masks, T-join table, parity ranges) |
| 1668–1749 | `buildSymmetry`, `listAut` (symmetry, wait lists, subgroup fallback) |
| 1750–1873 | Proved cases `theoremCase`/`tryTheorem`, special cases, `capList` |
| 1874–1967 | `run`, passes, `probeSeed`, `seedPass`, `runPasses` |
| 1968–2218 | Parallel search: `helperSetup`, `runChunk`, `runParallel`; `finish`; worker message handler |
| 2220–end | Page script: graph editor, search control, rendering of results |

## 17. Proof techniques for closed forms

The closed-form theorems (§4) share a small set of techniques. Each is listed with where it is
proved and where it is used.

* **Unimodular abelianization** (rose, onion). A homotopy equivalence acts on H₁(Γ; ℤ) by an
  element of GL(ℤ). The signed matrix A (`GraphMap.signedMatrix`) satisfies |A| ≤ M entrywise and
  A ≡ M (mod 2), and its restriction to the cycle space is unimodular (`GraphMap.cycles_bijOn`).
  On the rose the cycle space is all of ℤ^E, so det A = ±1. On a graph with two vertices,
  ℤ^E/H₁ ≅ ℤ and det A = (±1)·c, where c = ±1 if the vertex map is a bijection and c = 0 if it
  sends both vertices to one.
* **Vertex-collapse case split** (onion). If both vertices go to one vertex, every edge goes to a
  nontrivial closed path. In a bipartite graph such a path has even length, so every row sum is at
  least 2 and λ ≥ 2 (`onion_two_le_perronRoot_of_collapse`). Otherwise det A = ±1
  (`onion_isUnit_det`). Neither case assumes the other.
* **Entry-sum classification with Ham–Song** (onion, K₄). Ham–Song gives |M| − (n − 1) ≤ λⁿ, so
  only finitely many entry sums can beat a candidate. Those are classified by hand (onion,
  `entrySum_classification`) or by a kernel-checked enumeration (K₄).
* **Valence-two balance and collapse** (bouquet; general form in
  `BestvinaHandel/ValenceTwoWeights.lean`). A reduced path crosses the two edges a, b at a
  valence-two vertex equally often, up to 2 (`abs_crossDiff_le_two`). For a train track every
  fᵏ(e) is reduced, so the columns a, b of every Mᵏ differ by at most 2, and the left Perron
  eigenvector has w_a = w_b (`left_eigen_eq_of_bounded_diff`). Collapsing b into a (add row b to
  row a, drop column b) then keeps λ with a positive left eigenvector (`perronRoot_collapse`). On
  the bouquet this lands on the rose of the same rank. There it either has an irreducible
  collapsed matrix, so the rose theorem applies, or it has a proper class carrying λ, so Ham–Song
  applies.
* **Path-level fields in matrix-level statements** (bouquet). A matrix-level statement quantifies
  over matrices, not maps, so it must keep enough path information. Without the field `balanced`,
  the bouquet's matrix-level lower bound is false: for n = 1 there is a counterexample with
  λ ≈ 1.5214 < φ, the root of x³ − x − 2 (see `Bouquet.lean`). The field holds for every train
  track by the balance lemma above.
* **Folding equal images** (Bestvina–Handel Lemma 1.15, `BestvinaHandel/Fold.lean`). Suppose two
  edges have a common initial vertex, different terminal vertices and the same image. Folding them
  gives a map whose matrix lumps the two equal rows, with the same Perron root. Example: the
  bouquet minimizer sends S₁ and L₀ to the same path, and folds onto the rose minimizer. So its
  characteristic polynomial is x·(xⁿ⁺¹ − x − 1), and the factor x is the zero eigenvalue of the
  repeated row (det A = det M = 0, both vertices to one).
* **Potentials for train tracks** (`BestvinaHandel/Potential.lean`, barbells). To show that a map
  is a train track it suffices that every turn inside an edge image is legal. A function π on
  directions with π(Df d) = σ(π d) for an injective σ makes this a finite check: two directions
  with different π are never identified by any iterate of Df. Examples: a Df-invariant 2-colouring
  (`barbell2`), and a phase mod 2n + 2 that Df advances by one (`barbell1`).
* **Explicit inverse, Hamiltonian cycle, explicit eigenvector** (bouquet, barbells). The upper
  bound for an infinite family needs one map per n. Homotopy equivalence follows from an explicit
  inverse on the free group on the edges (`GraphMap.isHomotopyEquiv_of_inverse`), irreducibility
  from a Hamiltonian cycle in the transition graph, and the stretch factor from a positive
  eigenvector with entries powers of λ (`perronRoot_unique`).
* **Walk test vectors** (`PerronFrobenius/Walks.lean`, `barbell2`). Pick a set R of root edges
  with weights p, and finitely many walks through non-root edges in the transition graph. Put on a
  non-root edge v the sum of λ^(−|σ|)·(Σ_{t∈R} M(x,t) p_t) over the suffixes σ of the walks that start
  at v, where x is the last edge of σ. Then μu ≤ Mu holds automatically off R
  (`walkVec_le_mulVec`), and Collatz–Wielandt reduces μ ≤ λ to the |R| root rows
  (`le_perronRoot_of_walks`). Shortest walks (`exists_short_goodWalk`) have length at most the
  number of non-root edges m, so each costs at most a factor μ^(−m).
* **Two odd roots** (`PerronFrobenius/TwoRoots.lean`, `barbell2`). Suppose two roots s, o have an
  odd number of root letters in their rows, every other row has an even number, and a row whose
  root letters are exactly two copies of one root has a non-root letter. Then λ ≥ μ where
  μ^m(μ − 1) = 1 (`le_perronRoot_two_roots`). On `barbell2` with the two stems as roots, this is
  exactly what a vertex-permuting homotopy equivalence gives: a stem image joins different
  vertices, a loop image is closed, and S_jS_j is not a path while S_jS̄_j is not reduced.
* **Rank count on H₁** (`barbell2`, `card_stemRows`). If both vertices go to c, every image is a
  closed path at c, so a loop at the other vertex appears only after crossing a stem. Images with
  no stem letter then lie in the span of the n loops at c. The chain map is onto H₁ ≅ ℤ^(2n+1)
  (`GraphMap.cycles_bijOn`), so over ℚ at least n + 1 images must contain stem letters. Together
  with "every column is nonzero" this gives entry sum ≥ 4n + 3, and Ham–Song finishes for n ≥ 2.
* **Eigenvector-matching walk roots** (`barbell1`, `Barbell1/Swap.lean`). The roots of a walk test
  vector need not be a fixed set of edges. Take as roots the stem and every loop whose image
  crosses it, with the weights the optimal map's Perron eigenvector puts on them. Then the root
  rows hold with equality for the optimal map, so the bound is tight, and every other row is
  handled by the walk construction.
* **Ball-counting walk bound** (`barbell1`, `le_perronRoot_of_ball`). With a single root S, count
  the good rows in the ball of radius D around S in the transition graph, layer by layer. If the
  ball holds at least D + 1 − n of them for each D, one shortest walk to each gives the root value
  ≥ 2 Σ_{j<n} μ^(−(n+j)), which beats a single walk of length ≤ m.
* **Single-root bound** (`barbell1`, `Barbell1/Identity.lean`). One root S with M(S, S) ≥ 1 and a
  walk of length ≤ n to a row with M(x, S) ≥ 2 give μ ≤ 1 + 2μ⁻ⁿ, so λ ≥ the root of xⁿ(x − 1) = 2.
* **Winding numbers on a cycle** (bracelet, `Bracelet.wind`). Project the graph onto the n-cycle
  and count each letter ±1. A path from u to w then has winding ≡ w − u (mod n), with
  |winding| ≤ length and the same parity. The two edges of a pair have images with the same
  endpoints, so for n ≥ 4 their lengths cannot be 1 and 2 (`cost_ne_three`). With Ham–Song this
  turns the entry-sum budget 2n + 1 … 2n + 3 into one *bad* pair; every other pair maps to single
  letters (`unique_bad`).
* **Rotation from H₁ injectivity** (bracelet, `Bracelet.rotation`). Two edges of a good pair map
  to different single letters, since otherwise their difference cycle would die in H₁. So each good
  pair maps onto one pair π r, and π is injective. Consecutive good pairs then share orientation,
  and the vertex map is a rotation r ↦ r + k. The reflection case fails because it would leave a
  closed set of edges in the transition graph, against irreducibility (`not_closed`).
* **Determinant of the root rows** (bracelet, `Bracelet.det_unit`, `roots_shape`). The images of the
  bad pair p run from q = p + k to q + 1. Their coordinates on the two edges of q form a 2 × 2
  integer matrix, and H₁ surjectivity makes it unimodular, so both images wind once. With the
  winding count this leaves one root image a single letter y of q and the other one of x c d̄,
  c̄ d x or y x̄ y, where x is the other edge of q and c, d are the two edges of q ± 1.
* **Depth test vectors** (bracelet, `Bracelet.root_le_perronRoot`). Follow each edge forward along
  the good rows until it reaches the bad pair: its *depth* is the number of steps, its *tip* the
  root edge it lands on. The vector v e = U(tip e)/μ^(depth e) makes every good row exact, so
  Collatz–Wielandt reduces to the two root rows. The depth bound (≤ n − 1, and ≤ n − 2 away from
  the pair hit by the single-letter root) closes them for each of the three shapes.
* **Mod-2 homotopy-equivalence certificates** (3-bracelet, `Bracelet.not_he_of_even`). An
  enumeration of matrices alone can be fooled by maps that are irreducible train tracks but not
  homotopy equivalences: on the 3-bracelet, 48 such maps (e.g. a₀ ↦ a₁b̄₁a₁) stretch by
  2^(1/3) ≈ 1.2599 < λ\*. A cycle z with an odd entry whose image z·A under the signed matrix is
  even rules a map out: z·A = 2w, w = u·A by surjectivity on H₁ (`cycles_bijOn`), so z = 2u by
  injectivity, which has no odd entry. The enumeration tries the 15 nonzero 0/1 combinations of
  a cycle basis.
* **Exact eigenvector certificates in ℕ[λ]** (K₄, 3-bracelet). Maps that attain λ\* exactly
  need an exact subinvariant vector. Each entry is a list of nonnegative coefficients of
  1, λ, …, λ^(d−1); multiplication by λ is a fixed linear map on coefficients (for x⁶ − x³ − x − 1:
  (c₀, …, c₅) ↦ (c₅, c₀ + c₅, c₁, c₂ + c₅, c₃, c₄)), so λv ≤ Mv is checked coefficient by
  coefficient. The vectors come from a column of adj(xI − M) reduced modulo the polynomial; the
  generator is untrusted, as the kernel re-checks every inequality.
* **Segmented kernel checks** (3-bracelet, `Bracelet.all_seg`, `Bracelet.all_end`). The kernel
  keeps memory for the whole of one declaration (about 1.3 MB per leaf checked here), and frees it
  between declarations. A single `decide +kernel` over one vertex map ran out of memory at 15 GB;
  split into one theorem per few (a₀, a₁)-image pairs, each needs at most about 4 GB above the
  imports. The files holding the segments import each other in a chain, so that `lake` does not
  run several of them at once.
  `((L.drop a).take n).all f` for consecutive segments is glued by `all_seg`, and `all_end` closes
  the list once the offset passes its length. The segment boundaries come from an untrusted
  script; a wrong split only makes a theorem fail, never succeed.
* **Forbidden characteristic polynomials** (`Bouquet.charpoly_ne_of_lt`). The Perron root is a root
  of the characteristic polynomial (`charpoly_eval_perronRoot`). Suppose λ\* is the root of
  x^N − r(x). Then no valid matrix has characteristic polynomial x^N − q(x) with q(x) < r(x) for
  x > 1. For the bouquet this rules out x^(n+2) − 2, x^(n+2) − x − 1, x^(n+2) − 2x and
  x^(n+2) − x² − 1.

## 18. Conjectures: the generalized barbell

Let B(p, q, m) be the graph with vertices 0 and 1, p loops at 0, q loops at 1 and m edges from 0 to
1. It has E = p + q + m edges and rank E − 1. Special cases:
* B(1, 1, 1) is the barbell, with λ\* = NaN.
* B(p, 0, 2) is the bouquet.
* B(0, 0, m) is the onion.
* B(p, 0, 1) has a leaf, so λ\* = NaN.

The exhaustive search was run on every B(p, q, m) with E ≤ 8 and p ≥ q (the cases with q > p are
the same graphs with the two vertices swapped), and on nine further cases with E = 9 or 10. All the
values below agree with that data; none is proved.

* **Balanced case.** Suppose p + q ≥ 1, |p − q| ≤ 1, m ≥ 2 if q = 0, and not both m = 1 and
  p = q. Then λ\* is the largest root of x^E − x^(E−m) − x − 1. This was checked on 32 graphs, 8 of
  them predicted before the search was run. For p = 1, q = 0 the polynomial is x^(m+1) − 2x − 1, the onion with m + 1
  edges.
* **m = 1, p = q ≥ 2.** λ\* is the largest root of x^E − x^(E−1) − x² − 1. Checked for p = 2, 3, 4, 5.
* **m = 1, q = 1, p ≥ 2.** λ\* is the largest root of x^(p+1) − 2x − 1, the onion polynomial.
  Checked for p = 2, …, 6.
* **Unbalanced cases** have no single pattern. λ\* is not monotone in the rank: B(3, 1, 2) has
  λ\* ≈ 1.4253, more than B(2, 1, 2) with λ\* ≈ 1.3803. Some coincidences hold, for example
  B(2, 0, m) and B(1, 1, m) have the same λ\* for m = 3, …, 6.

### The balanced barbells `barbell1` and `barbell2`

The two symmetric families are
* `barbell1 n` = B(n, n, 1) = n(0-0) 0-1 n(1-1), rank 2n, and
* `barbell2 n` = B(n, n, 2) = n(0-0) 0-1 0-1 n(1-1), rank 2n + 1.

**Theorem** (`barbell2`). λ\*(`barbell2 n`) is the root > 1 of x^(2n+1) − x^(2n) − 1 for every
n ≥ 1 (`Proven Examples/Barbell2.lean`, `barbell2_min_stretchFactor`). This is the balanced-case
polynomial above divided by x + 1.

**Theorem** (`barbell1`). λ\*(`barbell1 n`) is the root > 1 of x^(2n+1) − x^(2n) − x² − 1 for every
n ≥ 2 (`Proven Examples/Barbell1.lean`, `barbell1_min_stretchFactor`; for n = 1 there is no
expanding map). For n = 5 the search found 28,800 = 2·5!·5!
optimal transition matrices, exactly the orbit of one matrix under the graph's symmetries (permute the
loops on each side, swap the sides). Search data:

| n | `barbell1 n` | `barbell2 n` |
|---|---|---|
| 1 | NaN | 1.465571 |
| 2 | 1.570147 | 1.324718 |
| 3 | 1.397035 | 1.255423 |
| 4 | 1.311216 | 1.213150 |
| 5 | 1.258770 | 1.184276 |
| 6 | 1.222961 | 1.163120 |

Every value in this table except n = 1 for `barbell1` is a theorem. The entries for `barbell2 5`
and n = 6 are the theorems' roots, not the results of a completed search.

**Proved: the upper bounds** (`Proven Examples/Barbell.lean`, `barbell1_upper`, `barbell2_upper`).
For every n there is an irreducible train track map with the stated stretch factor. Both maps
swap the two vertices and move the loops around the cycle A₀ → B₀ → A₁ → ⋯ → Bₙ₋₁ (Aᵢ at 0,
Bᵢ at 1):
* `barbell2`: A₀ ↦ S̄₀ S₁, Aᵢ ↦ Bᵢ (i ≥ 1), Bᵢ ↦ Aᵢ₊₁, Bₙ₋₁ ↦ A₀, S₀ ↦ S̄₁, S₁ ↦ B₀ S̄₀;
* `barbell1`: Aᵢ ↦ Bᵢ, Bᵢ ↦ Aᵢ₊₁, Bₙ₋₁ ↦ Ā₀ S B₀ S̄, S ↦ S̄ A₀.

(The table previously listed 1.285199 for `barbell2 3`. That value is wrong: the map above has
stretch factor 1.255423, checked by `map2_perronRoot` and by the page.)

**Proved: the lower bound for `barbell2`** (`Proven Examples/Barbell2.lean`). Matrix-level
relaxations that keep only parity information are too weak. For `barbell2 1` they allow λ = √2
when the vertex map is a bijection and λ = 2^(1/3) when it is not, both below λ\* ≈ 1.4656. The
proof adds two path-level facts, one for each kind of vertex map.
* *Vertices permuted.* The stems are roots of `le_perronRoot_two_roots` (§17). Reducedness supplies
  its third hypothesis: an image with exactly two letters, both on one stem S_j, is S_jS_j (not a
  path) or S_jS̄_j (not reduced). The proof builds a test vector from at most two shortest walks.
* *Vertices collapsed.* The rank count (§17) gives entry sum ≥ 4n + 3. For n ≥ 2, Ham–Song gives
  λ^(2n+2) ≥ 2n + 2 ≥ μ^(2n+2) (the last step uses e^(8/7) < 7/2). For n = 1, Ham–Song handles three
  or more rows with stem letters. With exactly two (the near loop L and one more edge x), the test
  vector u(L) = 1, u(x) = μ⁻²·(letters of f(x) outside {L, x}), u = μ⁻¹ elsewhere works unless
  M(x, x) ≥ 2, which already gives λ ≥ 2.

**Proved: the lower bound for `barbell1`** (`Proven Examples/Barbell1.lean`). The two-root parity
pattern of `barbell2` needs two stems, and one shortest walk per stem is too weak:
λ\*(`barbell1 n`) satisfies 1 = μ⁻¹ + μ^(−(2n−1)) + μ^(−(2n+1)). The proof splits on the vertex
map, with μ = λ\*(`barbell1 n`).
* *Vertices swapped* (`Barbell1/Swap.lean`, the tight case). A stem image joins different vertices,
  so M(S, S) is odd; a loop image is closed at the other vertex, so it crosses the stem an even
  number of times. The roots are S and the set T of loops whose image crosses the stem, with
  weights 1 on S and (μ − 1)μ^m on T, where m is the number of non-roots. This is the Perron
  eigenvector of the optimal map. A reduced image that crosses the stem must then use a loop at its
  own vertex, which settles |T| ≥ 2. For |T| = 1 a rank count on H₁ supplies one more letter in the
  image of the root loop, and a parity argument (every arc between non-roots switches sides) bounds
  the walk lengths.
* *Vertices fixed* (`Barbell1/Identity.lean`). M(S, S) ≥ 1, and S maps across some loop x₁ at a
  vertex c. Through the n loops at c there is a walk of length ≤ n from x₁ to a loop x whose image
  leaves c, so M(x, S) ≥ 2. The walk test vector with the single root S then gives λ ≥ the root of
  xⁿ(x − 1) = 2, well above μ.
* *Vertices collapsed* (`Barbell1/Collapse.lean`). Every image is closed at c. If M(S, S) > 0 then
  M(S, S) ≥ 2 and λ ≥ 2. Otherwise a rank count on H₁ gives at least n rows that cross the stem
  (twice). For n ≥ 3 a ball-counting walk bound around S finishes; for n = 2 one of two explicit
  test vectors does.

The train track property is not used in any case: the bound holds for every irreducible expanding
homotopy equivalence of `barbell1 n`.
