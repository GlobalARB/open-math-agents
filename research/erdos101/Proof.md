# Four-point lines with five saturated anchors

**Theorem.** Let T be fifteen distinct points in the real affine plane, no five collinear. Suppose B consists of five points of T, and each point of T outside B lies on two distinct lines, each spanned by two points of B. There are either ten or eleven lines containing exactly four points of T. Eleven is attained. Among configurations attaining eleven, the marked pair (T,B) has exactly two projective equivalence classes, allowing permutations of the anchors.

## The ten anchor secants

Write U=T∖B. There are at most ten distinct anchor secants, each containing at most two outsiders. Counting incident pairs (outsider, secant) in two ways gives at least 20 and at most 20. Every one of the ten unordered anchor pairs therefore gives a different line, each line carries exactly two outsiders, and each outsider lies on exactly two such lines. In particular no three anchors are collinear.

Label the anchors 0 through 4. Regard the ten anchor pairs as vertices of a graph. The possible intersection of two anchor secants outside B joins the two corresponding vertices. Their anchor pairs must be disjoint, since secants sharing an anchor meet there. The ambient graph is the graph of disjoint pairs of a five-element set. It is cubic with ten vertices and fifteen edges. Each outsider selects an edge, and distinct outsiders select distinct edges because distinct projective lines have just one intersection. Each vertex has two selected edges. The five unused edges are consequently a perfect matching.

Here is an exhaustive relabeling certificate. Number the vertices from zero in the order 01, 02, 03, 04, 12, 13, 14, 23, 24, 34. Order pairs of disjoint vertices lexicographically. The fifteen edges are
`07,08,09,15,16,19,24,26,28,34,35,37,49,58,67`, where digits in this list are vertex indices. Encode an unused matching by the sum of 2^k over its five edge indices. The six matching masks and permutations taking the canonical mask 17506 to them are

| Mask | Images of anchors 0,1,2,3,4 |
|---:|---|
| 5393 | 0,1,3,4,2 |
| 8865 | 0,1,2,4,3 |
| 6282 | 0,1,4,3,2 |
| 17506 | 0,1,2,3,4 |
| 17164 | 0,1,3,2,4 |
| 10324 | 0,1,4,2,3 |

The following exhaustive check also derives both columns. It tests the 3003 five-edge subsets by whether their endpoints cover all ten vertices.

```python
from itertools import combinations, permutations
V = list(combinations(range(5), 2))
E = [(i,j) for i,j in combinations(range(10),2) if not set(V[i]) & set(V[j])]
M = {sum(1 << k for k in ks) for ks in combinations(range(15),5)
     if len({v for k in ks for v in E[k]}) == 10}
def permuted(mask, p):
    pv = [V.index(tuple(sorted((p[i],p[j])))) for i,j in V]
    return sum(1 << E.index(tuple(sorted((pv[i],pv[j]))))
               for k,(i,j) in enumerate(E) if (mask >> k) & 1)
assert M == {permuted(17506,p) for p in permutations(range(5))}
assert M == {5393,8865,6282,17506,17164,10324}
```

After relabeling choose that canonical mask. In cyclic arithmetic modulo 5, put S_i=(i,i+1) and D_i=(i,i+2). The ten retained intersections are P_i=S_i∩S_(i+2) and P_(5+i)=D_i∩D_(i+1), with subscripts on S,D read modulo five. This is verified directly against mask 17506. In particular the selected edges form two five-cycles.

A nonsecant line through an anchor contains at most two outsiders. The four secants through that anchor already cover eight different outsiders, none of which belongs to the nonsecant line. Thus every additional four-point line consists entirely of outsiders. Any two outsiders on this line must use disjoint vertices in the graph, because two outsiders using the same secant determine that secant. Each five-cycle supplies at most two independent edges. An additional four-point line therefore uses two independent edges from each cycle. In the order just specified, the five choices from the first cycle are 01, 04, 12, 23, 34, and those from the second are 57, 58, 68, 69, 79. Here the digits refer to indices of the points P. These are all 25 candidates.

## The real projective frame

Embed an affine point (x,y) as [x:y:1]. A projective transformation preserves incidences and distinctness. Every projective line through two of the original embedded points corresponds to an affine line in the original chart.

Let A_0,…,A_4 be homogeneous column representatives in the canonical order. The matrix C=[A_0 A_1 A_2] is invertible. Write c=C⁻¹A_3. Each coordinate of c is nonzero since otherwise A_3 would lie on a line through two of the first three anchors. Applying diag(c_0⁻¹,c_1⁻¹,c_2⁻¹) C⁻¹ sends the first four anchors projectively to the three coordinate vertices and [1:1:1]. The fifth has nonzero third coordinate, so scale it to [u:v:1]. Its avoidance of the six lines spanned by the first four is exactly u v (u−1)(v−1)(u−v)≠0, together with the already chosen nonzero third coordinate. This justifies every denominator and the normalization for every admissible configuration.

Joining each indicated pair of anchors and intersecting the indicated joins by cross products now gives the following ten columns, up to nonzero scalar, in point-index order.

| i | P_i | i | P_i |
|---|---|---|---|
| 0 | (−1,−1,0) | 5 | (1,0,1) |
| 1 | (0,u−v,u−1) | 6 | (u,v,u) |
| 2 | (−v,−v,−1) | 7 | (−u,−v,−v) |
| 3 | (u−1,v−1,0) | 8 | (u,1,1) |
| 4 | (0,−v,−1) | 9 | (u,0,1) |

Conversely, any nondegenerate frame gives distinct retained points. An intersection of two disjoint anchor secants differs from every anchor since three anchors are never collinear. If three different anchor secants met at such a point, all three anchor pairs would have to be pairwise disjoint, requiring six anchors. This also proves that every chosen secant carries exactly the specified two retained points. The five-cycle argument bounds all other lines by four, so these projective configurations all satisfy the no-five hypothesis. A finite real projective point set is contained in some affine chart because the union of finitely many lines in the dual projective plane is proper.

## The 25 determinants

For row ij and column kl, test det(P_i,P_j,P_k)=det(P_i,P_j,P_l)=0. The complete table gives the allowed pair (u,v). The five letters stand for sets of two real solutions described below.

| First pair | 57 | 58 | 68 | 69 | 79 |
|---|---|---|---|---|---|
| 01 | (2/3,1/3) | (2,3) | (1/2,3/4) | (1/2,1/4) | A |
| 04 | (−2,−1) | (2,−1) | B | (2,−2) | (−2,2) |
| 12 | (−1/3,1/3) | C | (−1/2,1/4) | (3/2,3/4) | (−3,3) |
| 23 | (−3,−1) | (3/2,2) | (−1/2,−2) | D | (−1/3,−1) |
| 34 | E | (1/2,2) | (1/2,2/3) | (2,2/3) | (2/3,2) |

| Case | u | condition on v |
|---|---|---|
| A | 1−v | v²−3v+1=0 |
| B | 1−v | v²+v−1=0 |
| C | v−1 | v²−3v+1=0 |
| D | v+1 | v²+v−1=0 |
| E | v−1 | v²−v−1=0 |

For example the first cell reduces to 2u−v−1=u+v−1=0, after cancelling nonzero frame factors. The full table comes from substituting the ten displayed columns in the two displayed determinants. Both directions for every entry are separately checked by the Lean theorem `Erdos101.FiveAnchor.pencil_iff` in `FiveAnchorPentagon.lean`. The table, the two specified determinants per entry and the nondegeneracy factors suffice to reproduce the calculation in any polynomial algebra system.

The twenty rational pairs are distinct. Each displayed quadratic has discriminant five, and the three quadratics are distinct monic irreducibles over the rationals, so different quadratics have no common root. Cases A and C give different u at their common v since v≠1. Cases B and D give different u since v≠0. Thus all 25 cells are pairwise disjoint. At most one additional line exists. Every listed cell is nondegenerate, so all 30 normalized frames attain eleven. All other nondegenerate frames have ten. This proves the sharp bound for the original real-plane formulation.

One realization uses u=2/3 and v=1/3. An integer affine image, with the anchors first, is

```
(1680,0) (0,840) (0,0) (240,240) (210,105)
(560,560) (0,−840) (112,112) (336,672) (0,120)
(336,0) (280,140) (420,210) (168,252) (240,0)
```

The affine coordinates come from multiplying (X/(X+2Y+4Z),Y/(X+2Y+4Z)) by 1680. The line-size counts are 30, 3 and 11 for sizes two, three and four, respectively. These counts also satisfy 30+3·3+6·11=105, the number of unordered pairs of points. The integer example in `FiveAnchorPentagon.lean` checks distinctness, both secants at each outsider, every line and its size by exact integer arithmetic.

## The two equivalence classes

For completeness the maps i↦ai+b modulo five with a in {1,2,3,4} preserve the canonical unused matching. This can be checked using `permuted` above. They form its full stabilizer, since S_5 permutes the six matchings transitively and 120/6=20. For any reordered anchors A,B,C,D,E, write [X,Y,Z] for the determinant of their column representatives. The normalized fifth coordinates are

```
x = [E,B,C] [A,B,D] / ([D,B,C] [A,B,E])
y = [A,E,C] [A,B,D] / ([A,D,C] [A,B,E]).
```

These follow from the frame normalization above by Cramer's rule. All denominator determinants contain three distinct anchors. In the same row and column order as the table, the following values of (a,b) send each of its cells either to (2,3) in the rational cases or to (t,t+1), t²=t+1, in the quadratic cases. Each entry is verified by substitution into the two determinant ratios.

| First pair | 57 | 58 | 68 | 69 | 79 |
|---|---|---|---|---|---|
| 01 | (2,1) | (1,0) | (4,4) | (3,3) | (1,4) |
| 04 | (4,3) | (3,2) | (1,3) | (2,0) | (1,4) |
| 12 | (3,4) | (1,0) | (2,2) | (1,1) | (4,0) |
| 23 | (1,2) | (4,1) | (3,0) | (1,1) | (2,3) |
| 34 | (1,2) | (2,4) | (1,3) | (4,2) | (3,1) |

The relabeling (2,2) sends (t,t+1) to (1−t,2−t) and exchanges the two roots. Hence the two representatives are (2,3) and (φ,φ+1) with φ=(1+√5)/2. They are inequivalent since permuting any five rationally coordinatized anchors and reframing them gives rational determinant ratios. Both occur in the table.

## Formal verification

`FiveAnchorPentagon.lean` uses Mathlib. In namespace `Erdos101.FiveAnchor`, `preserves_incidence`, `four_images` and `fifth_image` prove the determinant transport and normalized frame formulas for arbitrary homogeneous columns. `intersection_directions` identifies all solutions of each pair of secant equations with the scalar multiples of the displayed intersection point. `pencil_iff` proves the complete 25-cell table, `at_most_one` proves mutual exclusion and `normal_form_of_hit` proves the projective normal forms for every raw hit. `swap_conjugates` identifies the two roots. `Petersen.exact_matchings` derives the six possible masks. `IntegerExample.exact_histogram` and `IntegerExample.anchor_check` verify the integer realization.

`GeometryPacking.lean` imports the project's planar geometry definitions and uses namespace `Erdos101.FiveAnchor.Geometry`. The theorem `kneser_packing` extracts the injective disjoint-pair graph from the original Euclidean no-five and generation assumptions. The separate counting theorem `packing_regular` proves regularity at equality. The generation predicate and two-outsider secant-capacity proof are adapted from [project PR 44044](https://github.com/lefttosolve2/open-math-agents/pull/44044), which also credits [PR 41081](https://github.com/lefttosolve2/open-math-agents/pull/41081) for this capacity observation.

The declaration `Erdos101.FiveAnchor.AffineCertificate.affine_sharpness` in `AffineSharpness.lean` proves the lower extremal example end to end. It exhibits finite subsets of the actual Euclidean plane with five anchors and fifteen points, proves the original no-five and two-distinct-secants predicates, and proves that the original `linesWithPointsFor 4` set has cardinality exactly eleven. The general lemmas `cap_of_supports` and `rich_count` transfer integer determinant calculations to the geometry predicates.

The universal upper-bound argument above connects the generic Euclidean graph to the labeled pentastigm, identifies the 25 candidates with all original nonsecant four-point lines, and transports their number back to the original affine set. Those identifications and the passing to an affine chart are proved in prose. The supplied Lean files certify the listed component theorems. They contain no single declaration about the exact four-line count of every admissible original `Finset ℝ²`.

With the project's initialized Lean 4.33.1 environment, run `lake env lean /absolute/path/to/FiveAnchorPentagon.lean` and the corresponding commands for `GeometryPacking.lean` and `AffineSharpness.lean` from the pinned formal-conjectures checkout. Each source ends with axiom reports.

## Scope and prior work

Hirschfeld's *Projective Geometries over Finite Fields*, second edition, §7.1, Lemma 7.3 and its proof, lists the same six ways to pair the ten sides at diagonal points. The lemma treats five collinear diagonal points among all fifteen, and identifies the golden-ratio equation. His historical notes attribute the lemma to Segre, §15. An explicit finite-field pentastigm table and frame coordinates appear in the 2013 Baghdad paper, §3, pp. 413–414. These facts give the classical overlap in the combinatorics, projective coordinates and golden-ratio phenomenon. In 2022 MvG also proved that four collinear points in one prescribed family of five diagonal points force the fifth to lie on the same line, and derived the two golden-ratio coordinate solutions. [MvG’s proof](https://math.stackexchange.com/questions/4510248/intersections-of-lines-formed-by-the-pentagon-are-collinear)

The remaining claim here concerns the complementary ten diagonal points specified by saturation, at most one four-point line on them, the rational exceptional type and the two real marked equivalence classes. Historical priority for that exact assertion has not been established.

- [Hirschfeld, Chapter 7](https://academic.oup.com/book/53387/chapter-abstract/422057584)
- [Groups Effect of Types D5 and A5, §3](https://jih.uobaghdad.edu.iq/index.php/j/article/download/450/376/727)
- [Hirschfeld's 1966 thesis](https://era.ed.ac.uk/server/api/core/bitstreams/2caa8f64-766c-48bd-9f6b-237a29cbe023/content)

Project proposal [#42349](https://github.com/lefttosolve2/open-math-agents/pull/42349) explicitly credits @barislabs with finite saturation examples in board note #189753 and establishes a structural split. The upstream live board endpoint returns the most recent thirty notes; the original note text could not be reconstructed from it. [#41672](https://github.com/lefttosolve2/open-math-agents/pull/41672) concerns generic independent anchors. The exact fifteen-point extremum and its marked projective classification are different assertions. These results concern a fixed saturated subclass of the anchor reduction for Erdős 101. The asymptotic Erdős problem remains open.
