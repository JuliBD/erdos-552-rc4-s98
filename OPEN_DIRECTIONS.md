# Open Directions & Research Handoff — Erdős Problem #552

This document records the mathematical angles explored beyond the verified single-value proof $R(C_4, S_{98}) = 109$, the exact obstructions encountered, and concrete starting points for anyone continuing work on **Erdős Problem #552**.

---

## 1. Problem Dual & Current Boundary

Write $f(n) = R(C_4, S_n) = R(C_4, K_{1,n})$. Every question about $f(n)$ is equivalent to an extremal minimum-degree question for $C_4$-free graphs:
$$f(n) > N \iff \exists\;\text{$C_4$-free graph } G \text{ on } N \text{ vertices with } \delta(G) \ge N - n.$$

- **Upper bound (Parsons 1975):** $f(n) \le n + \lfloor\sqrt{n-1}\rfloor + 2$ for all $n$.
- **Lower bound (Burr–Erdős–Faudree–Rousseau–Schelp 1989):** $f(n) \ge n + \sqrt{n} - 6 n^{11/40}$ for all $n$ (improving to $-O(n^{21/80})$ using Baker–Harman–Pintz prime gaps $p_{k+1} - p_k \ll p_k^{0.525}$, though not formalized here).
- **The \$100 Erdős conjecture (still completely open):** For every $c > 0$, do there exist infinitely many $n$ such that
  $$f(n) \le n + \sqrt{n} - c \;?$$
- **What is verified in this repo:** $f(98) = 109$ (Lean 4 kernel-checked in [Erdos552.lean](Erdos552.lean), independently audited in [AUDIT.md](AUDIT.md)), sitting inside the non-prime-power gap around $10^2 = 100$.

Define the **Reiman slack** of a $d$-regular $C_4$-free graph on $N$ vertices as
$$s := (N - 1) - d(d - 1) \ge 0.$$
Reiman double-counting only rules out $s < 0$, which can never beat $n + \sqrt{n} + O(1)$.

---

## 2. Angles Tried & Obstructions Found

### Angle A — Polarity-Graph Deletions ($ER(q)$)
- **What was tried:** Deleting structured point/line sets from the Erdős–Rényi orthogonal polarity graph $ER(q)$ of $PG(2, q)$ ($N = q^2 + q + 1$, $\delta = q$), plus hybrid $k$-line deletions ([er_polarity.py](er_polarity.py), [verify_all_q_deletions.py](verify_all_q_deletions.py), [test_hybrid_deletions.py](test_hybrid_deletions.py)).
- **Result:** Reproduces dense bands of lower bounds near prime-power squares $q^2$ (widest for $q = 2^m$, narrower for odd $q$).
- **Obstruction:** Locked to finite fields $\mathbb{F}_q$. Between consecutive prime powers $q_k < q_{k+1}$, any deletion from $ER(q_k)$ or $ER(q_{k+1})$ inherits the prime-gap error $O(n^{21/80})$.

### Angle B — Fixed-$r$ Multipartite $\mathbb{Z}_m$-Lifts (SAT)
- **What was tried:** Searching for $C_4$-free $r$-partite $\mathbb{Z}_m$-lifts ($N = rm$) using CaDiCaL SAT ([search_multipartite_sat.py](search_multipartite_sat.py), [sweep_d10.py](sweep_d10.py)).
- **Result:** Discovered the 10-regular 108-vertex graph `G108` ($r = 4, m = 27 \implies f(98) = 109$), proving that the non-existence of a projective plane of order $10$ does **not** automatically force a drop below the Reiman/Parsons ceiling when Reiman slack is moderate ($s = 17$). Also produced 7-regular $N = 48$ ($f(41) = 49$), 6-regular $N = 36, 40, 42$, and 10-regular $N = 112$ ($f(102) \ge 113$).
- **Exact asymptotic obstruction (Cauchy–Schwarz barrier):**
  In an $r$-partite $\mathbb{Z}_m$-lift of degree $d$ with $d_{ij}$ shifts between parts $i$ and $j$ ($\sum_{j \ne i} d_{ij} = d$), avoiding $C_4$ within two parts requires all non-zero intra-part differences to be distinct in $\mathbb{Z}_m$:
  $$\sum_{j \ne i} d_{ij}(d_{ij} - 1) \le m - 1.$$
  By Cauchy–Schwarz, $\sum_{j \ne i} d_{ij}^2 \ge \frac{d^2}{r - 1}$, so
  $$d^2 - (r - 1)d \le (r - 1)(m - 1) \quad \Longrightarrow \quad d \lesssim \sqrt{1 - \frac{1}{r}}\,\sqrt{N}.$$
  - At $N = 108, r = 4, d = 10$, the $+3d$ linear term saves it: $10^2 - 30 = 70 \le 3 \cdot 26 = 78$.
  - Asymptotically, **any fixed $r$** loses $\Omega(\sqrt{N})$ and cannot beat prime-gap bounds.

### Angle C — Continuous Spectral & Hankel Moment Upper Bounds
- **What was tried:** For a $d$-regular $C_4$-free graph with adjacency matrix $A$, every distinct pair of vertices has $0$ or $1$ common neighbors, giving the **spectral slack identity**
  $$A^2 + C = (d - 1)I + J,$$
  where $C$ is the $\{0,1\}$-adjacency matrix of pairs with $0$ common neighbors (regular of degree $s$). We tested positivity of the $3 \times 3$ Hankel moment matrix on $(m_0, m_1, m_2, m_3, m_4)$ over $\mathbf{1}^\perp$, using exact $\mathrm{tr}(A^4) = N d (2d - 1)$ and combinatorial bounds on $6t(G) = \mathrm{tr}(A^3)$.
- **Result (negative):** Continuous moment positivity passes for **every** $(N, d)$ with $s \ge 0$ (even $s = 0$, where eigenvalues $d, \pm\sqrt{d-1}$ satisfy all continuous moment inequalities).
- **Takeaway:** Purely continuous spectral or low-order moment relaxations are blind to prime powers vs. non-prime-powers and cannot beat Reiman.

### Angle D — Spectral Integrality at Small Slack ($s = 0, 1$)
- **What works at $s = 0, 1$:** Integrality of $\mathrm{tr}(A) = 0$ and algebraic-integer multiplicities kill almost all cases:
  - **$s = 0$ ($C = 0$):** $A^2 = (d - 1)I + J \implies \sqrt{d-1} \mid d \implies d = 2$ (Friendship Theorem).
  - **$s = 1$ ($C = M$, a perfect matching; $N = d^2 - d + 2$ even):** On $\mathbf{1}^\perp$, $A^2$ has eigenvalues $d - 2$ (mult $N/2 - 1$) and $d$ (mult $N/2$). Then $\mathrm{tr}(A) = 0$ forces either $d - 2 = k^2$ with $k \mid 2$ ($d \in \{3, 6\}$, and $d = 3$ fails mod-3 triangle count) or $d = k^2$ (all even $k$ fail parity of $N/2$, and all $3 \mid k$ fail mod-3 triangle count).
- **Why it breaks down for larger $s$:** On `G108` ($s = 17$), the slack matrix $C$ has eigenvalues spanning $[-10.68, 6.72]$ and smears $A$ into **55 distinct generic eigenvalues** in $[-4.00, 4.44]$, completely destroying eigenvalue-integrality rigidity.

---

## 3. Key Structural Finding — Exact Triangle-Forcing Identity

In any $C_4$-free graph $G$, every edge lies in **at most 1 triangle** (equivalently, every neighborhood $N(v)$ is a matching plus isolated vertices). For a $d$-regular $C_4$-free graph on $N = d^2 - d + 1 + s$ vertices with $t(G)$ triangles:
- Adjacent pairs with $0$ common neighbors (edges not in triangles): $\text{adj\_slack} = \frac{Nd}{2} - 3t(G)$.
- Non-adjacent pairs with $0$ common neighbors:
  $$\text{nonadj\_slack} = \frac{N(N - 1 - d^2)}{2} + 3t(G) = \frac{Ns}{2} - \text{adj\_slack} \ge 0.$$

This forces the two-sided triangle bound:
$$\frac{N(d - s)}{2} \;\le\; 3t(G) \;\le\; N\left\lfloor\frac{d}{2}\right\rfloor.$$

| Specimen | $N$ | $d$ | Slack $s$ | Triangles $t$ (vs. max) | `adj_slack` | `nonadj_slack` | Distinct $A$-eigs |
|---|---:|---:|---:|---:|---:|---:|---:|
| Hoffman–Singleton | 50 | 7 | 7 | 0 / 50 (0%) | 175 | 0 | 3 |
| $ER(7)$ | 57 | 7..8 | 1.96 | 56 / 73 (77%) | 56 | 0 | 7 |
| `rpart_N36_d6_r4_m9.txt` | 36 | 6 | 5 | 36 / 36 (100%) | 0 | 90 | 9 |
| `rpart_N48_d7_r4_m12.txt` | 48 | 7 | 5 | 48 / 48 (100%) | 24 | 96 | 9 |
| `rpart_N108_d10_r4_m27.txt` | 108 | 10 | 17 | 162 / 180 (90%) | 54 | 864 | 55 |

**Consequences:**
1. **Triangle-free graphs cannot beat $N = d^2 + 1$** (Hoffman–Singleton is tight at $50 = 7^2 + 1$).
2. **Any $C_4$-free graph below $d^2 + 1$ is forced to be triangle-rich** (e.g., at $N = 100, d = 10$, at least $17$ triangles are mandatory; `rpart_N48_d7` beats Hoffman–Singleton by 2 vertices specifically by hitting 100% triangle saturation).
3. **Odd $d$ immediately forces $s \ge 1$** ($N \ge d^2 - d + 2$).
4. In the tight regime $s \ll d$, almost every edge belongs to a unique triangle, so $G$ is nearly a **3-uniform linear hypergraph** (partial Steiner triple system) with at most 1 common neighbor between distinct vertices.

---

## 4. Concrete Pickup Roadmap

### A. Finite Exact Ramsey Targets (Immediate Computational Pickup)
1. **$n = 44$ ($51 \le f(44) \le 52$):** Gap of 1. Since $d = 7$ exists at $N = 48, 50, 52$, test whether a $C_4$-free graph on $N = 51$ with $\delta \ge 7$ (e.g. fifty degree-7 vertices + one degree-8 vertex) exists. Finding one settles $f(44) = 52$; proving nonexistence gives $f(44) = 51$.
2. **$n = 99, 100, 102$ (right next to $n = 98$):**
   - $n = 99$: $109 \le f(99) \le 110$ (a 109-vertex $C_4$-free graph with $\delta \ge 10$ settles $f(99) = 110$).
   - $n = 100$: $109 \le f(100) \le 111$ (a 110-vertex graph with $\delta \ge 10$ settles $f(100) = 111$).
   - $n = 102$: `rpart_N112_d10_r4_m28.txt` already gives $113 \le f(102) \le 114$.
3. **Exact threshold of $d = 10$ in $N \in [100, 107]$:** Determining the smallest $N$ admitting a $C_4$-free graph with $\delta \ge 10$ pinpoints how much Reiman slack non-algebraic graphs require when no projective plane of order $10$ exists. Note that $N \le 100$ forces $\ge 17$ triangles; encoding triangle-saturated templates into SAT may sharply cut the search space.

### B. Theoretical Upper-Bound Avenues (Toward Proving #552)
1. **Triangle-saturated / linear-hypergraph structure ($N \le d^2$):** Exploit $3t(G) \ge \frac{N(d-s)}{2}$ to study whether near-100% triangle-covered $C_4$-free graphs obey stronger combinatorial or spectral constraints than general $C_4$-free graphs.
2. **Small-slack spectral & quadratic-form obstructions ($s = 2, 3$):** Extend the $s = 1$ analysis to $s = 2$ (where $C$ is a union of cycles) and test whether Bruck–Ryser–Chowla–style rational congruence obstructions on $A^2 + C = (d-1)I + J$ survive small perturbations $C$, especially at forbidden orders like $d = 14$ ($N \approx 196$).
3. **Integer / higher-order SDP bounds:** Since continuous $(m_0 \dots m_4)$ moments fail, any SDP/flag-algebra attack must incorporate either higher-order local motifs (triangles + $C_5$ + slack-graph degree constraints) or integrality cuts.

### C. Theoretical Lower-Bound Avenues (Beating the Prime-Gap Barrier $n^{21/80}$)
1. **Growing-$r$ abelian lifts:** Letting $r$ grow with $N$ removes the fixed-$r$ Cauchy–Schwarz barrier. For example, $r \sim N^{1/3},\; m \sim N^{2/3}$ has a 2-part Cauchy–Schwarz loss of only $\sim \frac{1}{2} N^{1/6}$ (better than Baker–Harman–Pintz's $N^{21/80} = N^{0.2625}$). The key open question is whether 3-part and 4-part $C_4$-freeness ($S_{ij} + S_{jk}$ disjointness) can be satisfied explicitly without relying on finite fields $\mathbb{F}_q$.
2. **Perturbed / glued polarity graphs:** Modifying or gluing $ER(q_1)$ and $ER(q_2)$ across prime-power gaps to reduce the dependence on $p_{k+1} - p_k$.
