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

   Exploiting $\mathbb{Z}_{27}$ shift-invariance (`adj108_shiftV`), Lean 4's kernel verifies both $C_4$-freeness (`G108_isC4Free`) and 10-regularity (`G108_deg_eq_10`) in **17 seconds**.

### Significance & Literature Check
$n = 98$ lies in the middle of the prime-power gap between $9^2 = 81$ and $11^2 = 121$ (directly below the non-prime-power square $10^2 = 100$, where no projective plane exists):
- **Parsons (1975):** covers $n = 81, 82$ ($q = 9$) and $n = 121, 122$ ($q = 11$).
- **Wu–Sun–Zhang–Radziszowski (2015):** covers $n = q^2 - 2$ ($79, 119$).
- **Zhang–Chen–Cheng (2017, *Finite Fields Appl.* 45, 73–85):** covers odd $q$ down to $n = q(q-1) - 2\lceil q/4 \rceil$, which for $q = 11$ stops at $n = 104$ (and for $q = 9$ covers $n \in \{66, 68, 70\}$).
- **Boza (2024, `arXiv:2409.12770`):** covers $n \le 37$.

Thus $n = 98$ sits cleanly inside the uncovered gap $n \in [83, 103]$. Polarity-graph deletion from $ER(11)$ only achieves $\delta = 10$ down to $N = 113$ ($n = 103$), whereas `G108` achieves $\delta = 10$ on $N = 108$ vertices—locking in the exact Parsons upper bound $R(C_4, S_{98}) = 109$!

*(We also constructed a 10-regular $C_4$-free 4-partite $\mathbb{Z}_{28}$-lift on $N = 112$ vertices giving $R(C_4, S_{102}) \ge 113$, as well as 6-regular $C_4$-free lifts on $N = 36, 40, 42$ and a 7-regular lift on $N = 48$.)*

## Reproduction & Axiom Audit

```bash
lake build Erdos552
```

Expected `#print axioms` output:
```text
'Erdos552.R_C4_S98_eq_109' depends on axioms: [propext, Classical.choice, Quot.sound]
```
