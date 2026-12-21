# Research Report — Erdős Problem #552: Pure Lean 4 Kernel-Checked Proof of $R(C_4, S_{98}) = 109$

## Problem Statement
**Erdős Problem #552** (\$100 prize): Determine the Ramsey number $R(C_4, S_n) = R(C_4, K_{1,n})$, and determine whether for every $c > 0$ there exist infinitely many $n$ with $R(C_4, S_n) \le n + \sqrt{n} - c$.

## Main Verified Result (Pure Lean 4.37.1 Kernel)

In [Erdos552.lean](Erdos552.lean) (pure Lean 4.37.1, **zero external dependencies**, **zero `sorry`**, **zero `native_decide`**), we prove:

$$\mathbf{R(C_4, S_{98}) = 109}$$

specifically:
```lean
theorem R_C4_S98_eq_109 :
    (∀ G : SimpleGraph 109, IsC4Free G → ∃ u : Fin 109, 98 ≤ nonDeg G u) ∧
    (∃ G : SimpleGraph 108, IsC4Free G ∧ ∀ u : Fin 108, nonDeg G u < 98)
```

### Proof Ingredients
1. **Upper Bound (`upper_bound_109`, $R(C_4, S_{98}) \le 109$):**
   Proved from first principles via the Reiman double-counting bound (`reiman_bound`): any $C_4$-free graph on $109$ vertices with $\delta(G) \ge 11$ would satisfy $109 \cdot 11 \cdot 10 \le 109 \cdot 108$ ($11{,}990 \le 11{,}772$), contradiction. Hence some vertex has degree $\le 10$ and $\ge 98$ non-neighbors (a blue $S_{98}$).
2. **Lower Bound (`lower_bound_108`, $R(C_4, S_{98}) > 108$):**
   We construct an explicit **10-regular $C_4$-free 4-partite $\mathbb{Z}_{27}$-lift graph `G108`** on $4 \times 27 = 108$ vertices ($540$ edges), defined by 6 inter-orbit shift sets mod 27:
   - $O_0 \to O_1$: $\{0, 4, 13\}$
   - $O_0 \to O_2$: $\{0, 5, 12\}$
   - $O_0 \to O_3$: $\{0, 1, 3, 11\}$
   - $O_1 \to O_2$: $\{1, 17, 18, 20\}$
   - $O_1 \to O_3$: $\{3, 10, 25\}$
   - $O_2 \to O_3$: $\{1, 15, 19\}$

   Exploiting $\mathbb{Z}_{27}$ shift-invariance (`adj108_shiftV`), Lean 4's kernel verifies both $C_4$-freeness (`G108_isC4Free`) and 10-regularity (`G108_deg_eq_10`).

### Independent check

Label vertices $(i,t)$ with $0\le i<4$ and $t\in\mathbb Z_{27}$. For each listed shift $s$ from $i$ to $j$, join $(i,t)$ to $(j,t+s)$ for every $t$. Include no other edges.

The [Python checker](audit_ramsey.py) reconstructed this graph and matched the [adjacency file](rpart_N108_d10_r4_m27.txt) exactly. Among all 5,778 unordered pairs, 918 had zero common neighbors and 4,860 had one. No pair had two, so no four-cycle exists. Every vertex has exactly 97 non-neighbors.

### Literature and priority

**The equality is verified. Priority remains unconfirmed.** The upper bound is classical. An earlier four-cycle-free graph on 108 vertices with minimum degree at least 10 would already imply the lower bound, even if its authors never mentioned Ramsey numbers.

- [Zhang, Chen and Cheng on polarity graphs](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X) give families near prime-power squares. Their [other 2017 paper](https://research.polyu.edu.hk/en/publications/some-values-of-ramsey-numbers-for-csub4subversus-stars/) gives 104, 106 and 108 leaves for $q=11$ and 66, 68 and 70 for $q=9$ in the odd family.
- [Boza, version 2, Theorem 10](https://arxiv.org/pdf/2409.12770) completes the table through 38 leaves and also determines the value for 67 leaves.

The [extended literature search](LITERATURE.md) derives $108\le R(C_4,S_{98})\le109$ from prior work. It also checks the published cyclic configuration on 108 points. Neither that construction nor the other sources examined supplied the missing lower bound of 109. The search did not establish the status of every input from 83 to 103 or the optimality of any deletion strategy for $ER(11)$. This single case leaves the general and asymptotic questions open.

The [other checked graphs](README.md#what-the-graphs-establish) include a 112-vertex witness giving $R(C_4,S_{102})\ge113$. The 108-vertex witness gives the same lower bound of 109 for 98, 99 and 100 leaves. Only at 98 does that bound match the classical upper bound.

## Reproduction & Axiom Audit

```bash
lean Erdos552.lean
python audit_ramsey.py
```

The source check produced the following axiom report.
```text
'Erdos552.R_C4_S98_eq_109' depends on axioms: [propext, Classical.choice, Quot.sound]
```
