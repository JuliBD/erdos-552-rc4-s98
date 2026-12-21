# Erdős problem #552 — four-cycle versus star

**Verified result** $R(C_4,K_{1,98})=109$. Here $n$ counts the leaves of the star $S_n=K_{1,n}$. The [Lean proof](Erdos552.lean) establishes both bounds. An [independent checker](audit_ramsey.py) checks the stored graph against the construction and tests every pair of vertices. The [literature review](LITERATURE.md) found no earlier determination of this value. Priority remains unconfirmed.

See the [research report](RESEARCH.md) for the construction, the [audit](AUDIT.md) for proof details, references and limitations, [open directions](OPEN_DIRECTIONS.md) for the angles explored beyond $n=98$ and pickup roadmap, and the [preprint PDF](paper/main.pdf) ([Typst source](paper/main.typ)).

> **AI-assisted proof:** This result was discovered, formalized, and audited with AI assistance using **Gemini Neon 4** (SAT search, construction of $G_{108}$, Lean 4 formalization, and structural analysis) and **Astra 6.3** (independent verification, extended literature review, and cyclic-configuration exclusion). All core claims are kernel-checked in pure Lean 4.37.1 and cross-checked by standalone Python scripts.

## Reproduce the result

Run from this directory with Lean 4.37.1 and Python 3.10 or later.

~~~powershell
lean Erdos552.lean
python audit_ramsey.py
~~~

The Python checker uses only the standard library. The main 108-vertex certificate is sufficient for the central result. The checker also tests any other matching adjacency files present locally.

## What the graphs establish

Write $f(n)=R(C_4,S_n)$. An $N$-vertex $C_4$-free graph of minimum degree $d$ has maximum complement degree $N-1-d$. Thus $f(n)\ge N+1$ for every $n\ge N-d$. Increasing the leaf count does **not** increase this lower bound automatically.

At $n=N-d$, avoiding the star on $N+1$ vertices would require minimum degree at least $d+1$. If $d(d+1)>N$, the $d(d+1)$ or more two-edge walks from a fixed vertex that avoid returning to it must repeat an endpoint, forcing a four-cycle. This gives the matching upper bound in the rows marked with equality.

| Vertices | Minimum degree | Leaves | Conclusion from these checks | Files checked |
|---:|---:|---:|:---|---:|
| 36 | 6 | 30 | $f(30)=37$ | 1 |
| 40 | 6 | 34 | $f(34)=41$ | 1 |
| 42 | 6 | 36 | $f(36)\ge43$ | 1 |
| 48 | 7 | 41 | $f(41)=49$ | 3 |
| 108 | 10 | 98 | $f(98)=109$ | 1 |
| 112 | 10 | 102 | $f(102)\ge113$ | 1 |

Only the 98-leaf case is formalized here. These are deductions from the eight local files, with no claim that the bounds are best known or that the files represent distinct isomorphism classes.

## Scope of the experiments

- [Polarity graphs](er_polarity.py), [single deletions and deletion sets](verify_all_q_deletions.py) and [hybrid deletions](test_hybrid_deletions.py) explore selected induced subgraphs. The three deletion patterns remove the absolute points and nucleus for even $q$, or use an exterior or secant line for odd $q$. A successful endpoint calculation alone cannot establish a full interval of exact values or rule out better deletions.
- The 7-regular Hoffman–Singleton graph on 50 vertices gives $f(43)=51$ by the counting argument above. For 44 leaves it gives $f(44)\ge51$. A lower bound of 52 needs a 51-vertex witness of minimum degree at least 7.
- [Modular Sidon sets](search_c4_free.py) provide a sufficient condition for a four-cycle-free sum graph. [Rewiring](search_rewire.py) and [cyclic lift searches](sweep_d10.py) look for additional witnesses. An unsuccessful heuristic search does not prove nonexistence.

## General question

[Erdős #552](https://erdosproblems.ai/wiki/problems/ramsey_theory/E0552) asks for $f(n)$ in general and, in particular, whether for every $c>0$ infinitely many $n$ satisfy

$$f(n)\le n+\sqrt n-c.$$

The finite results here leave this question open. The proposed prime-gap refinement with error term $(1+o(1))n^{21/80}$ remains unproved in this project. A possible approach to upper bounds uses $N\delta(G)/2\le e(G)\le \mathrm{ex}(N,C_4)$ for every $C_4$-free graph $G$.
