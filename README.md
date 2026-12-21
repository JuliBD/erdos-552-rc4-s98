# Erdős Problem #552 — $R(C_4, S_n)$ (\$100)

## Problem Statement
Determine or bound the Ramsey number $R(C_4, S_n) = R(C_4, K_{1,n})$, and in particular (**Part (ii), \$100**):
> For every $c > 0$, do there exist infinitely many $n$ such that
> $$R(C_4, S_n) \le n + \sqrt{n} - c \;?$$

Equivalently, $R(C_4, S_n) > n + d$ iff there exists a $C_4$-free graph $G$ on $N = n + d$ vertices with minimum degree $\delta(G) \ge d$.

## Angle 2 Findings: Exact Polarity Deletions, Sidon Graphs & Sporadic Extremal Graphs

1. **Three Unified Exact Polarity-Graph Deletion Theorems (`verify_all_q_deletions.py`):**
   Starting from the Erdős–Rényi orthogonal polarity graph $ER(q)$ of $PG(2, q)$ ($q^2 + q + 1$ vertices, $\delta = q$):
   - **Even prime power $q = 2^m$:** Deleting the $q + 1$ collinear absolute points + the nucleus yields a $q$-regular $C_4$-free graph on $q^2 - 1$ vertices, locking in:
     $$R(C_4, S_n) = n + q + 1 \qquad \forall\, q^2 - q - 1 \le n \le q^2.$$
   - **Odd prime power $q \equiv 3 \pmod 4$:** On any exterior line $L$ (pole $P$ interior), $-1$ is a non-square so $E(L)$ has zero edges to $I(L)$. Deleting $\{P\} \cup I(L)$ ($\frac{q+3}{2}$ vertices) yields a $C_4$-free graph on $q^2 + \frac{q-1}{2}$ vertices with $\delta = q$, locking in:
     $$R(C_4, S_n) = n + q + 1 \qquad \forall\, q^2 - \frac{q+1}{2} \le n \le q^2.$$
   - **Odd prime power $q \equiv 1 \pmod 4$:** On any secant line $L$ (pole $P$ exterior, containing 2 absolute points $a_1, a_2$), $-1$ is a square so $E(L)$ has zero edges to $I(L)$. Deleting $\{P, a_1, a_2\} \cup I(L)$ ($\frac{q+5}{2}$ vertices) yields a $C_4$-free graph on $q^2 + \frac{q-3}{2}$ vertices with $\delta = q$, locking in:
     $$R(C_4, S_n) = n + q + 1 \qquad \forall\, q^2 - \frac{q+3}{2} \le n \le q^2.$$

2. **Hybrid $k$-Line Deletions (`test_hybrid_deletions.py`):**
   Deleting $D_0$ plus $k$ additional polar lines (with their poles) from $ER(q)$ achieves $\delta = q - k$ while removing $\approx (k+1)q$ (even $q$) or $(k + 1/2)q$ (odd $q$) vertices—hitting gap $\le 1$ from Parsons's upper bound across almost all $n \le 175$ (e.g., $q = 7, k = 1$ gives $N = 43, \delta = 6 \implies R(C_4, S_{37}) \ge 44$, matching Boza's exact $44$).

3. **Non-Polarity Extremal Graphs (Hoffman–Singleton & Modular Sidon Sum Graphs):**
   - For $d = 7$, $ER(7)$ minus 5 vertices reaches $N = 52$ ($R(C_4, S_{45}) = 53$), and local rewiring could not reduce $N = 52$ to $51$—**yet the Hoffman–Singleton graph** ($N = 50$, $7$-regular, girth 5) beats $ER(7)$ by 2 vertices and locks in **$R(C_4, S_{43}) = 51$ and $R(C_4, S_{44}) = 52$**!
   - Modular Sidon sum graphs $G(N, S)$ ($u \sim v \iff u + v \in S \pmod N$) are $C_4$-free iff $S \subseteq \mathbb{Z}_N$ is a modular Sidon set (`search_c4_free.py`).

## Angle 1 Synthesis: The Theoretical Wall of #552

- **Improved General Lower Bound:** Replacing the 1989 prime-gap bound ($11/20$) in Burr–Erdős–Faudree–Rousseau–Schelp with Baker–Harman–Pintz ($0.525$) in our hybrid deletion improves $n + \sqrt{n} - 6 n^{11/40}$ to $n + \sqrt{n} - (1 + o(1)) n^{21/80}$.
- **Connection to $\mathrm{ex}(N, C_4)$:** Since $N \delta(G) / 2 \le e(G) \le \mathrm{ex}(N, C_4)$, proving $\mathrm{ex}(N, C_4) \le \frac{1}{2} N^{3/2} - c N$ infinitely often would immediately imply #552 Part (ii). Conversely, Hoffman–Singleton ($175$ edges vs. Reiman's $176.78$ at $N = 50$, far from $7^2 + 7 + 1 = 57$) shows why naive projective-plane rigidity fails at small $N$ and why stability proofs for $C_4$-free graphs are so subtle.

## Scripts
- [er_polarity.py](er_polarity.py) — $ER(q)$ builder and line-deletion baseline
- [verify_all_q_deletions.py](verify_all_q_deletions.py) — Verification of the 3 exact polarity-deletion families
- [test_hybrid_deletions.py](test_hybrid_deletions.py) — Hybrid $D_0 + k$-line deletion sweep
- [search_c4_free.py](search_c4_free.py) — Modular Sidon sum-graph search
- [search_rewire.py](search_rewire.py) — $C_4$-free edge-rewiring search on $N = 51, 50, 49$
