// Preprint draft in Typst (compatible with Typst 0.12+)
// Compile with: typst compile paper/main.typ paper/main.pdf

#set document(
  title: "A Lean-Verified Proof of R(C_4, K_{1,98}) = 109 via a Twisted Z_27-Lift",
  author: "Julian Doehl",
)

#set page(
  paper: "a4",
  margin: (x: 2.4cm, y: 2.4cm),
  numbering: "1",
)

#set text(
  font: "New Computer Modern",
  size: 10.5pt,
  lang: "en",
)

#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")

#show heading.where(level: 1): it => block(
  above: 1.4em,
  below: 0.65em,
  text(size: 12pt, weight: "bold", it),
)

#show heading.where(level: 2): it => block(
  above: 1.1em,
  below: 0.5em,
  text(size: 10.5pt, weight: "bold", it),
)

#let theorem-box(kind, number, title: none, body) = block(
  above: 0.9em,
  below: 0.9em,
  inset: (left: 0.9em, y: 0.45em, right: 0.4em),
  stroke: (left: 1.5pt + luma(120)),
  [
    *#kind #number#if title != none [ (#title)].* #emph(body)
  ],
)

#let proof(body) = block(
  above: 0.4em,
  below: 1.0em,
  [
    #emph[Proof.] #body #h(1fr) $square$
  ],
)

// --- Title Block ---
#align(center)[
  #text(size: 15.5pt, weight: "bold")[
    A Lean-Verified Proof of $R(C_4, K_(1,98)) = 109$ \
    via a Twisted $ZZ_27$-Lift
  ]

  #v(0.8em)
  #text(size: 11pt)[Julian Doehl] \
  #text(size: 9.5pt, fill: luma(90))[
    Repository & Lean 4 formalization: #link("https://github.com/JuliBD/erdos-552-rc4-s98") \
    December 2026
  ]
]

#v(0.8em)

// --- Abstract ---
#pad(x: 1.2cm)[
  #text(size: 9.5pt)[
    *Abstract.* We prove that the cycle--star Ramsey number $R(C_4, K_(1,98))$ equals $109$, closing the prior gap $108 <= R(C_4, K_(1,98)) <= 109$ in the non-prime-power region around $10^2$. The upper bound follows from Reiman double-counting. For the lower bound, we construct an explicit 10-regular $C_4$-free graph $G_108$ on $108$ vertices as a $4$-partite $ZZ_27$-lift defined by a twisted $3$-set difference packing: three base sets $A, B, C subset.eq ZZ_27$ of sizes $3, 3, 4$ whose difference sets are pairwise disjoint and cover $24$ of the $26$ non-zero residues modulo $27$, together with three non-zero twist constants $(15, 25, 17)$ on opposite edges of $K_4$. Unlike the published cyclic symmetric configuration $108_10$---for which we verify that every polarity has $8$ or $12$ absolute points---this $4$-orbit lift has no intra-orbit edges and avoids absolute points altogether. Both bounds are formally verified in pure Lean~4.37.1 with zero external dependencies, no `sorry`, and no `native_decide`, and are cross-checked by an independent Python audit. As immediate corollaries, we obtain $h(108) = 10$ for Erdős Problem~\#85, as well as $R(C_4, W_98) = 109$ and $R(C_4, T) = 109$ for every tree $T$ of maximum degree $98$ and order $99 <= |V(T)| <= 108$.
  ]
]

#v(0.6em)

= Introduction

For a star $S_n = K_(1,n)$ with $n$ leaves, the cycle--star Ramsey number $R(C_4, S_n)$ is the smallest integer $N$ such that every red--blue edge coloring of $K_N$ contains either a red $4$-cycle $C_4$ or a blue $K_(1,n)$. Equivalently, coloring the edges of a simple graph $G$ red and its non-edges blue gives the exact dual characterization:
$
  R(C_4, S_n) > N <==> exists "a" C_4"-free graph" G "on" N "vertices with" delta(G) >= N - n.
$

Erdős Problem~\#552 asks to determine $R(C_4, S_n)$ in general and, specifically, whether for every $c > 0$ there exist infinitely many $n$ such that
$
  R(C_4, S_n) <= n + sqrt(n) - c.
$
Parsons @parsons1975 established the general upper bound $R(C_4, S_n) <= n + floor(sqrt(n - 1)) + 2$ and exact values at $n = q^2$ and $n = q^2 + 1$ for prime powers $q$ using orthogonal polarity graphs $"ER"(q)$ of $"PG"(2, q)$. Burr, Erdős, Faudree, Rousseau, and Schelp @befrs1989 proved the general lower bound $R(C_4, S_n) >= n + sqrt(n) - 6 n^(11 slash 40)$ via prime gaps. Subsequent polarity-graph deletions @zcc2017a @zcc2017b determine dense families of exact values near prime-power squares, while Boza @boza2024 completes the exact table through $n <= 38$ and also determines $n = 67$.

Between consecutive prime powers, however, wide gaps remain---most notably around the non-prime-power square $10^2 = 100$, where no projective plane of order $10$ exists. For $n = 98$, combining Zhang, Chen, and Cheng's value $R(C_4, S_108) = 119$ @zcc2017b with Boza's neighborhood-deletion bound @boza2024[Corollary 7] gives $R(C_4, S_98) >= 108$, while Parsons's bound gives $R(C_4, S_98) <= 109$. In this note we settle the exact value $R(C_4, S_98) = 109$.

We emphasize two points of scope: first, settling a single finite value leaves the asymptotic question of Erdős Problem~\#552 completely open; second, our literature search (documented in `LITERATURE.md` in the accompanying repository) found no prior determination of $R(C_4, S_98) = 109$ across Ramsey, minimum-degree, regular Turán, girth, and symmetric-configuration sources, though priority remains conditional on the scope of that search.

= Main Result and Immediate Corollaries

#theorem-box("Theorem", "1")[
  $R(C_4, K_(1,98)) = 109$.
]

Because $R(C_4, K_(1,98)) > 108$ and $R(C_4, K_(1,98)) <= 109$ translate directly into minimum-degree thresholds for $C_4$-free graphs on $108$ vertices, Theorem~1 immediately yields the following consequences.

#theorem-box("Corollary", "2", title: "Erdős Problem #85 at N = 108")[
  The largest attainable minimum degree of a $C_4$-free graph on $108$ vertices is $h(108) = 10$, and the least minimum-degree threshold forcing a $C_4$ on $108$ vertices is $f(108) = 11$.
]

#theorem-box("Corollary", "3", title: "Wheels and Trees")[
  Let $W_98$ denote the wheel on $99$ vertices ($98$ rim vertices and one hub). Then
  $
    R(C_4, W_98) = 109,
  $
  and $R(C_4, T) = 109$ for every tree $T$ with maximum degree $Delta(T) = 98$ and order $99 <= |V(T)| <= 108$.
]

#proof[
  For wheels, Zhang, Broersma, and Chen @zbc2014 proved $R(C_4, W_n) = R(C_4, K_(1,n))$ for all $n >= 6$ (see also the self-contained proof in @czz2025[Theorem 3.5]). For trees of order $m$ and maximum degree $Delta$, Burr et al. @befrs1989 proved $R(C_4, T_(m, Delta)) = max{4, m + 1, R(C_4, K_(1, Delta))}$ (see @czz2025[Theorem 3.1]). Substituting $Delta = 98$, $R(C_4, K_(1,98)) = 109$, and $99 <= m <= 108$ yields $R(C_4, T) = 109$.
]

#block(above: 0.5em, below: 0.8em)[
  *Remark (Downward Propagation).* Applying Boza's closed-neighborhood deletion lemma @boza2024[Corollary 7] to $G_108$---removing a vertex $v$ and its $10$ neighbors---leaves a $C_4$-free graph on $97$ vertices of minimum degree at least $9$, giving $R(C_4, K_(1,88)) >= 98$ (within $1$ of Parsons's upper bound $99$).
]

= Upper Bound

#theorem-box("Proposition", "4")[
  Every $C_4$-free graph $G$ on $109$ vertices contains a vertex with at least $98$ non-neighbors; hence $R(C_4, K_(1,98)) <= 109$.
]

#proof[
  Suppose for contradiction that every vertex $u in V(G)$ has at most $97$ non-neighbors. Since $G$ is simple on $109$ vertices, every vertex has degree $d(u) >= 108 - 97 = 11$. Fix any vertex $u in V(G)$. There are at least $11$ neighbors $v in N(u)$, and each such $v$ has at least $10$ neighbors $w != u$. This yields at least $11 times 10 = 110$ ordered pairs $(v, w)$ with $u tilde.op v tilde.op w$ and $w != u$. Because only $108$ choices of $w in V(G) without {u}$ exist, the pigeonhole principle produces two distinct vertices $v_1, v_2 in N(u)$ sharing a common neighbor $w != u$, forming the $4$-cycle $u - v_1 - w - v_2 - u$, a contradiction.
]

= The Lower-Bound Graph $G_108$

== Construction as a Twisted $3$-Set Difference Packing

Let $V = {0, 1, 2, 3} times ZZ_27$ be a set of $4 times 27 = 108$ vertices partitioned into four orbits $O_i = {i} times ZZ_27$. Define three base subsets of $ZZ_27$:
$
  A = {0, 4, 13}, quad B = {0, 5, 12}, quad C = {0, 1, 3, 11},
$
and three twist constants $(c_1, c_2, c_3) = (15, 25, 17) in ZZ_27^3$. Assign six inter-orbit shift sets $S_(i j) subset.eq ZZ_27$ ($0 <= i < j <= 3$) by pairing opposite edges of $K_4$:
#align(center)[
  #table(
    columns: 4,
    inset: 6pt,
    stroke: (x, y) => if y == 0 { (bottom: 0.8pt + black) } else { none },
    align: (left, left, left, left),
    [*Edge pair*], [*Shift set $S_(i j)$*], [*Opposite edge*], [*Twisted shift set*],
    [$(0, 1)$], [$A = {0, 4, 13}$], [$(2, 3)$], [$A + 15 = {1, 15, 19}$],
    [$(0, 2)$], [$B = {0, 5, 12}$], [$(1, 3)$], [$B + 25 = {3, 10, 25}$],
    [$(0, 3)$], [$C = {0, 1, 3, 11}$], [$(1, 2)$], [$C + 17 = {1, 17, 18, 20}$],
  )
]

Define $G_108 = (V, E)$ by joining $(i, t)$ to $(j, t + s mod 27)$ for every $0 <= i < j <= 3$, $t in ZZ_27$, and $s in S_(i j)$, with no intra-orbit edges.

== Structural Properties of $G_108$

#theorem-box("Proposition", "5")[
  The graph $G_108$ is $10$-regular and $C_4$-free on $108$ vertices. Consequently, every vertex has exactly $97$ non-neighbors, and $R(C_4, K_(1,98)) >= 109$.
]

Beyond regularity and $C_4$-freeness (verified both formally in Section~6 and exhaustively by Python), $G_108$ exhibits several notable structural features:

1. *Disjoint difference packing.* The non-zero difference sets $Delta A = {plus.minus 4, plus.minus 9, plus.minus 13}$, $Delta B = {plus.minus 5, plus.minus 7, plus.minus 12}$, and $Delta C = {plus.minus 1, plus.minus 2, plus.minus 3, plus.minus 8, plus.minus 10, plus.minus 11}$ are pairwise disjoint in $ZZ_27$ and together cover $24$ of the $26$ non-zero residues; every orbit misses the same pair $plus.minus 6 mod 27$.
2. *Role of the holonomy twist.* In an untwisted $(ZZ_2 times ZZ_2 times ZZ_27)$ lift, paths $(0, t) -> (1, t + a) -> (3, t + a + b)$ and $(0, t) -> (2, t + b) -> (3, t + b + a)$ automatically close into $4$-cycles. Here the non-zero twist discrepancy $c_2 - c_1 equiv 10 equiv.not 0 mod 27$ shifts those endpoints apart and eliminates the commuting Klein-$4$ squares.
3. *Common-neighbor and triangle counts.* Across all $binom(108, 2) = 5778$ unordered vertex pairs, $918$ pairs have $0$ common neighbors and $4860$ pairs have $1$ common neighbor (and $0$ pairs have $>= 2$). The graph has $540$ edges and $162$ edge-disjoint triangles---$90%$ of the $C_4$-free maximum $108 floor(10 slash 2) slash 3 = 180$. By contrast, the best known girth-$>= 5$ graph on $108$ vertices has $505$ edges @goedgebeur2025, illustrating that dense $C_4$-free witnesses below $d^2 + 1$ rely heavily on triangles.
4. *Slack-graph maximality.* Let $C = 9 I + J - A(G_108)^2$ be the $17$-regular adjacency matrix of vertex pairs with $0$ common neighbors. Its clique number is $omega(C) = 3$, so no vertex of degree $>= 4$ can be appended directly to $G_108$ without creating a $C_4$.

= Comparison with Cyclic Configurations $108_10$

A $d$-regular $C_4$-free graph on $N$ vertices is equivalent to a symmetric $N_d$ configuration admitting a polarity with *no absolute points*: its adjacency matrix is a symmetric zero-diagonal $N times N$ binary matrix with row sums $d$ and no all-ones $2 times 2$ submatrix.

Cyclic $108_10$ configurations exist in the design-theory literature: Davydov et al. @davydov2013 and Buratti and Stinson @burattistinson list the modular Golomb ruler
$
  D = {0, 2, 8, 27, 32, 36, 39, 49, 50, 65} subset.eq ZZ_108,
$
whose $90$ non-zero ordered differences are distinct. Using `check_configurations.py` in our repository, we verified that:
1. Under Weisfeiler--Leman color refinement with point $0$ individualized, the $216$-vertex bipartite incidence graph refines to $216$ singleton colors, so the point stabilizer is trivial and all part-preserving automorphisms are translations $(x, j) |-> (x + a, j - a)$.
2. Consequently, every duality pairs point $x$ with line $x + t$ for some $t in ZZ_108$. Its absolute points satisfy $2x + t in D mod 108$, which has *$8$ or $12$ solutions* for every $t in ZZ_108$. Deleting self-loops drops those vertices to degree $9$, so no polarity of the cyclic configuration yields a $10$-regular graph.
3. Exhaustive backtracking over all modular rulers of size $10$ in $ZZ_108$ (normalized to contain $0$ and $1$) finds exactly $32$ rulers, all in the single affine orbit of $D$.

By contrast, partitioning $108 = 4 times 27$ with zero intra-orbit edges completely bypasses the cyclic absolute-point equation $2x + t in D$.

= Formal Verification in Lean 4 and Independent Audit

Both Proposition~4 and Proposition~5 are formally verified in `Erdos552.lean` using pure Lean~4.37.1 with *zero external dependencies* (no Mathlib), zero `sorry`, and zero `native_decide`. The top-level theorem is:

```lean
theorem R_C4_S98_eq_109 :
    (∀ G : SimpleGraph 109, IsC4Free G → ∃ u : Fin 109, 98 ≤ nonDeg G u) ∧
    (∃ G : SimpleGraph 108, IsC4Free G ∧ ∀ u : Fin 108, nonDeg G u < 98)
```

To keep kernel reduction fast without `native_decide`, the proof exploits the $ZZ_27$ shift invariance of $G_108$ (`adj108_shiftV`), factoring common-neighbor verification over `Fin 4` $times$ `Fin 27` (`countCN`, `checkC4All_ok`). Running `#print axioms Erdos552.R_C4_S98_eq_109` reports only the three standard Lean axioms:
```text
'Erdos552.R_C4_S98_eq_109' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To reproduce both the Lean kernel proof and the independent Python checks from the repository root (`https://github.com/JuliBD/erdos-552-rc4-s98`):
```bash
lean Erdos552.lean
python audit_ramsey.py
python check_configurations.py --all
```
The standalone checker `audit_ramsey.py` (standard library only) reconstructs $G_108$ from the six shift sets, verifies exact adjacency equality with `rpart_N108_d10_r4_m27.txt`, and checks every unordered pair without symmetry reduction.

= AI Assistance Disclosure

This work is an AI-assisted mathematical proof and literature investigation developed with *Gemini Neon 4* (SAT formulation, discovery of $G_108$, Lean~4 formalization, structural analysis, and manuscript drafting) and *Astra 6.3* (independent verification, literature and prior-art audit, and cyclic-configuration exclusion). All mathematical claims are mechanically verified by the Lean~4.37.1 kernel (`Erdos552.lean`) and independently cross-checked by the standalone Python scripts (`audit_ramsey.py` and `check_configurations.py`).

#bibliography("references.bib", style: "ieee")
