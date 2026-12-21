# Audit of the claimed value for 98 leaves

**Verified** $R(C_4,K_{1,98})=109$. I found no prior determination in the sources below. Priority remains unconfirmed. This settles one input of Erdős #552 and leaves the asymptotic question open.

## Independent proof

Color the edges of the [supplied graph](rpart_N108_d10_r4_m27.txt) red and all remaining pairs blue. The [standalone checker](audit_ramsey.py) reconstructs the six shift sets' graph from the report and checks exact adjacency equality. It checks row labels, vertex ranges, simplicity, symmetry and degree, then intersects neighbor sets for every unordered pair without symmetry reduction.

All 108 red degrees are 10, giving 540 red edges and blue degree 97 everywhere. Of 5,778 pairs, 918 have zero common red neighbors and 4,860 have one. A red four-cycle would give its opposite vertices two common red neighbors, even if the cycle had chords. The blue graph has no 98-leaf star. Thus 108 vertices do not suffice.

On 109 vertices, avoiding a blue 98-leaf star forces every red degree to be at least 11. From any fixed vertex there are at least 11 × 10 = 110 red two-edge walks that do not immediately return. Only 108 endpoints are available. Two walks to the same endpoint have different middle vertices and form a red four-cycle. Thus 109 vertices suffice.

## Formal statement and reproduction

Run in this directory with the pinned Lean and Python 3.10 or later.

~~~powershell
lean --version
lean Erdos552.lean
python audit_ramsey.py
~~~

Lean 4.37.1 checked the source directly, exiting successfully. The final theorem reports only propext, Classical.choice and Quot.sound. The file uses no sorry or native_decide. Its simple graphs are symmetric and loopless, so the two common neighbors in the forbidden configuration are distinct from both endpoints. Complement degree explicitly excludes the vertex itself. The final theorem states the forcing and counterexample propositions directly. Restriction of a coloring to fewer vertices preserves avoidance, giving the usual least-order interpretation.

SHA-256 of the local files, including line endings

- Erdos552.lean — 1FB3DF9FDAF51CC32FF6281D724356AC46C1A5F4CE102006407AAD75D9461B93
- rpart_N108_d10_r4_m27.txt — 6BA4682CA43219F046F2762DE1BD26CB7DE0F911A7D6E5C8A576070AC65BE454

## Priority and scope

- The upper bound is classical. See [Zhang, Chen and Cheng on polarity graphs](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X). The contribution to investigate for priority is the lower bound. Any earlier 108-vertex four-cycle-free graph with minimum degree at least 10 would suffice, even without regularity or explicit mention of Ramsey numbers.
- The [other Zhang, Chen and Cheng paper](https://research.polyu.edu.hk/en/publications/some-values-of-ramsey-numbers-for-csub4subversus-stars/) gives 104, 106 and 108 leaves for q = 11 in its odd family. For q = 9 the corresponding inputs are 66, 68 and 70. Neither family reaches 98. The even family uses even prime powers, excluding 10.
- [Boza v2](https://arxiv.org/pdf/2409.12770), Theorem 10, completes the table through 38 and gives 67 as well. The report's cutoff of 37 is incorrect. Remark 12 gives a lower bound through 82. The [literature summary for #552](https://erdosproblems.ai/wiki/problems/ramsey_theory/E0552) records additional families beyond those listed in the report. I could not access the original erdosproblems.com discussion directly.
- I also checked related [minimum degree work on #85](https://aixiv.online/problems/erdos-85), [recent #552 entries](https://aixiv.online/problems/erdos-552) and [computational results for 39 and 51](https://github.com/zach7036/c4-star-ramsey). These checks cannot establish that the entire interval 83–103 was open or that 113 is optimal for deletions from ER(11). Neither assertion is needed.

## Other local evidence

All eight adjacency files passed. The same elementary counting test gives exact values 37, 41 and 49 for 30, 34 and 41 leaves respectively. The 41-leaf result also appears in [earlier work on #85](https://hexagonmath.org/pdf/2611.00091v1). The 42- and 112-vertex files give lower bounds 43 and 113 for 36 and 102 leaves respectively. This test alone gives no matching upper bound in those two cases.

The README infers a value for 44 leaves from the Hoffman–Singleton graph on 50 vertices. That graph alone yields only a lower bound of 51 for 44 leaves. To prove a lower bound of 52 requires a 51-vertex witness. More generally a witness at one order does not automatically give witnesses of the same minimum degree at all larger orders. The other general claims in the README were outside this single-value audit.
