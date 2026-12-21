# Prior art for the 98-leaf case

Search date 21 December 2026. Write $r(n)=R(C_4,K_{1,n})$.

**Finding.** I could derive $108\le r(98)\le109$ from previous work. I found no previous proof of the upper endpoint as an equality, including through the graph and design formulations below. The [local certificate](RESEARCH.md) therefore appears to supply a new lower bound, conditional on the scope of this search. Priority remains unconfirmed. The question is whether *any* sufficient witness or implication predates this result, regardless of isomorphism to the local graph.

## Recovering the earlier bounds

1. [Zhang, Chen and Cheng (2017)](https://research.polyu.edu.hk/en/publications/some-values-of-ramsey-numbers-for-csub4subversus-stars/) give $r(q(q-1)-t)=q^2-t$ for the stated odd prime powers and even offsets. With $q=11,t=2$ this gives $r(108)=119$.
2. [Boza, v2, Corollary 7](https://arxiv.org/pdf/2409.12770#page=3) gives $r(2m+1-r(m))\ge m$. Substitution gives $r(217-119)=r(98)\ge108$. Equivalently, start with a 118-vertex witness of minimum degree at least 10, delete edges if necessary until the minimum degree first reaches 10, choose a vertex of degree 10 and remove its closed neighborhood. Each remaining vertex loses at most one neighbor. This yields 107 vertices of minimum degree at least 9.
3. Parsons gives $r(98)\le98+\lceil\sqrt{98}\rceil+1=109$. See [Chen, Zhang and Zhang (2025), §2](https://ccj.pku.edu.cn/Article/DownLoad?id=679227200979013&type=ArticleFile#page=4). The local proof also gives this upper bound by elementary counting.
4. A possible stronger implication via Boza's Theorem 6 with $a=98,b=11$ would require $r(109)>120$. I found no such bound. The odd family above would require the excluded offset $t=1$ at 109.

**A deceptively close formula.** The same 2017 paper gives $r((q-1)^2+t)=(q-1)^2+q+t$ for $t\in\{-2,0,1\}$ with **even** prime power $q\ge4$. Taking $q=11,t=-2$ produces exactly the desired numbers but violates the parity hypothesis. The odd family at $q=11$ would require $t=12$, beyond its maximum of 6. The [near-square family](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X) would require $t=23$ at $q=11$. Smaller prime powers have squares at most 81. See also [Gonçalves et al., Theorem 4.1](https://arxiv.org/pdf/1710.06383#page=9) for the distinction between ordinary and multipartite Ramsey results.

## Equivalent formulations checked

- **Star, wheel and tree.** [Small Ramsey Numbers, revision 18, §3.3.1 and §4.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS1/pdf#page=21) tabulates through 41 and gives references to larger cases. [OEIS A006672](https://oeis.org/A006672) lists terms through 38. I checked the general families separately. [Chen et al., Theorems 3.1 and 3.5](https://ccj.pku.edu.cn/Article/DownLoad?id=679227200979013&type=ArticleFile#page=6) imply that a wheel with 98 rim vertices and one hub has this same Ramsey number, as does any tree of maximum degree 98 and order 99 through 107. Searches included both wheel indexing conventions ($W_{98}$ and $W_{99}$), both star conventions and quadrilateral terminology.
- **Minimum degree.** For [Erdős #85](https://erdosproblems.ai/wiki/problems/ramsey_theory/E0085) the equivalent statements are $h(108)=10$ for the largest attainable minimum degree without a four-cycle and $f(108)=11$ for the least degree threshold forcing one. The elementary bound $d(d-1)\le107$ excludes 11. I also checked [recent #85 entries](https://aixiv.online/problems/erdos-85), [#552 entries](https://aixiv.online/problems/erdos-552), [the 49-vertex study](https://hexagonmath.org/pdf/2611.00091v1) and [other public computations](https://github.com/zach7036/c4-star-ramsey). The [#552 bibliography](https://erdosproblems.ai/wiki/problems/ramsey_theory/E0552) was accessible. Direct access to the original erdosproblems.com discussion was blocked.
- **Regular Turán numbers.** A prior $\mathrm{rex}(108,C_4)\ge540$ would suffice. [Tait and Timmons, Theorem 1.1](https://arxiv.org/pdf/2005.02907#page=2) give an asymptotic lower bound that does not supply this finite witness. An ordinary extremal graph with 540 edges need only have *average* degree 10. Conversely, an irregular graph of minimum degree 10 would qualify.
- **Girth and cages.** The [Dynamic Cage Survey](https://www.combinatorics.org/files/Surveys/ds16/ds16v3-2013.pdf#page=36) reports a degree-10 girth-5 construction of order 124. [Goedgebeur et al., Table 1](https://arxiv.org/pdf/2508.05562#page=4) report 505 edges at order 108 for girth at least five, below the necessary 540. These are construction records, not impossibility results. The local graph has 162 triangles, so a cage search alone would miss it. Searches also covered girth pair (3,6), four-cycle-free Cayley graphs and triangle counts.
- **Incidence matrices.** A 10-regular witness is equivalent to a symmetric zero-diagonal 108 by 108 binary matrix with row sums 10 and no all-ones 2 by 2 submatrix. Its rows define a symmetric configuration with a polarity having no absolute points. A generic symmetric configuration has equal numbers of points and lines, but may lack that polarity. Its bipartite incidence graph has 216 vertices. A bipartite witness on 108 vertices itself is impossible since each part would need at least $1+10\cdot9=91$ vertices.

## Checking the published cyclic configuration

[Davydov et al., Tables 6.1 and 7.1](https://arxiv.org/pdf/1312.3837#page=23) list the cyclic parameters $108_{10}$. [Buratti and Stinson, Table 1](https://www.dlib.si/stream/URN%3ANBN%3ASI%3Adoc-7Z4W0GBR/cf9b597f-df84-49ad-b19c-9625ad32c6b1/PDF#page=7) give the modular ruler $D=\{0,2,8,27,32,36,39,49,50,65\}$.

The following is a local computation, separate from the Lean proof. Run [check_configurations.py](check_configurations.py) with Python 3.10 or later.

~~~powershell
python check_configurations.py
python check_configurations.py --all
~~~

1. Number points and lines modulo 108, with incidence $x+j\in D$. This is the translate construction with line labels negated. The 90 nonzero ordered differences are distinct. Swapping the two parts preserves incidence.
2. Color points and lines separately and give point 0 its own color. Repeatedly refine by current color and the multiset of neighbor colors. Every part-preserving automorphism fixing 0 preserves all these colors. The computation ends with **216 singleton colors**, so that stabilizer is trivial. Translations $(x,j)\mapsto(x+a,j-a)$ already act transitively on points. Hence they are all the part-preserving automorphisms.
3. Composing with the swap gives all dualities. Each pairs point $x$ with line $x+t$ for some constant $t$. The absolute points solve $2x+t\in D$. There are **8 or 12** for every choice of $t$. Removing the loops would drop those degrees to 9. Thus no relabeling yields the required adjacency matrix.
4. The full run checks all cyclic developments of a single base block. Among 107 nonzero residues only 71 are nonunits, so one of the 90 differences is invertible. Translation and unit multiplication normalize two marks to 0 and 1. The recursion extends marks in increasing order and rejects repeated differences. It found **32 normalized rulers**, exactly the normalized affine images of the published ruler. Affine changes preserve incidence up to relabeling.

This excludes direct identification of points with lines for this cyclic family. It leaves open modified graphs, noncyclic configurations, irregular witnesses and sources outside the search. The local construction has four orbits of size 27 under the displayed shift, so that shift does not make it a single cyclic development on 108 points.
