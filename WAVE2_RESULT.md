# Wave 2 — How far the alternating recurrence extends

**Partial result.** Write \(r=n-k\) and \(N=\binom n2\). On the requested range \(n\le 2k\), the new exact algorithm runs in
\[
                       2^{N-r^2+O(n^{3/2}\log(n+2))}
\]
bit operations. At \(n=2k\) this improves the leading exponent from \(n^2/2\) in the Wave 1 bound to \(n^2/4\). The diagonal **correction** is computable in polynomial time. Computing the full diagonal **count** by this recurrence still requires strict interior corrections. For instance the term for one isolated specified vertex uses \(f(2k-1,k)\).

There is a matching obstruction for enumerating individual graphs with nonzero correction in the strict interior. Even a single Nemhauser–Trotter class with a unique all-half optimum contains \(2^{N-r^2-O(n)}\) such graphs when \(r=\Theta(n)\) and \(2r<n\). This leaves the uniform scalar \(2^{o(n^2)}\) question open.

Run `./verify_wave2.sh` to reproduce the numerical checks and Lean proofs. Run `python3 wave2.py 10 5` to compute \(f(10,5)=4645358121794\). With one argument, `python3 wave2.py 20` computes only the correction on 20 vertices. The general strict interior search is impractical at large sizes.

## 1. A scalar correction at every size

For a graph \(G\) on \(V\), let \(P(X)\) indicate that some cover of size at most \(k\) avoids \(X\). Equivalently \(X\) lies inside an independent set of size at least \(r\). Define
\[
 e_k(G)=\sum_{X\subseteq V}(-1)^{|X|}P(X),\qquad
 E(n,k)=\sum_G e_k(G).
\]
Write \(H(n,k,x)=\sum_G P(X)\) for a specified \(x\)-set. Relabeling preserves the sum. The algorithm uses
\[
\begin{aligned}
 f(n,k)=H(n,k,0)&=E(n,k)-\sum_{x=1}^n(-1)^x\binom nx H(n,k,x),\\
 H(n,k,x)&=\sum_{j=0}^{\min(k,n-x)}
  \binom{n-x}j\,2^{\binom{n-1}2-\binom{n-1-j}2}
  H(n-1-j,k-j,x-1) \qquad(x>0).
\end{aligned}
\]
The first equation isolates the empty term. For the second, choose the neighborhood of one label in \(X\). All its neighbors are forced into the cover, so their incident pairs among the other labels are free. See `Counting.lean` for the full proof and for capping an oversized budget. Wave 1 gives \(E(n,k)=0\) when \(2k<n\).

We compute \(E(2k,k)\) by a second dynamic program and \(E(n,k)\) for \(n<2k\) by a pruned enumeration. At \(r\le2\) the program can use the elementary all-graphs or all-but-one count directly. The only cached nontrivial inputs are six regenerated **signed sums** in the strict interior.

## 2. Polynomial time for the missing diagonal term

### Which graphs contribute

Suppose \(n=2k\) and \(e_k(G)\ne0\). Some eligible cover exists. In fact **every** such cover \(C\) has size \(k\) and its complement \(I\) is a cover too.

To prove this, suppose \(C\) violates the conclusion. Then \(|I|\ge k\). Every eligible cover misses a point of \(I\), since otherwise it must be \(I\) and \(|I|=k\). Split \(X=Y\cup Z\) with \(Y\subseteq C,\ Z\subseteq I\). Fix \(Y\). If no eligible cover avoids \(Y\), its entire sum is zero. Otherwise choose \(D\) of minimum **total size** among covers of just the crossing edges that avoid \(Y\), have size at most \(k\), and miss at least one point of \(I\). A full cover avoiding \(Y\) supplies a candidate. Fix \(v\in I\setminus D\).

For any eligible full cover \(F\) avoiding \(Y\cup Z\), let \(B\) take the union of \(D,F\) on \(C\) and their intersection on \(I\). Let \(S\) do the reverse. Both hit every crossing edge, and \(B\) also covers the edges inside \(C\). If \(|B|>k\), then
\[
 |S|=|D|+|F|-|B|<|D|\le k\le |I|.
\]
Thus \(S\) misses a point of \(I\) and contradicts minimality. Hence \(B\) is eligible and avoids \(Y\cup Z\cup\{v\}\). Toggling \(v\) cancels the sum for this \(Y\). This proves the claim.

Consequently any contributing graph has minimum cover size exactly half its order and is bipartite. Every proper two-coloring is balanced because both sides are covers. The zero-vertex graph has weight one.

### Removing the coloring multiplicity

Set \(w(G)=e_{n/2}(G)\) for even \(n\), and zero for odd \(n\). Put \(D_n=\sum_G w(G)\). In particular \(D_0=1\).

For a disjoint union \(G_1\sqcup G_2\),
\[
 w(G_1\sqcup G_2)=w(G_1)w(G_2).
\]
If either side of the equation is nonzero, both pieces are bipartite with minimum cover size exactly half their own order. For the left side this follows by restricting a proper coloring and using additivity of minimum cover size, since a smaller side in either piece is already a cover. The right side follows from the support claim. Every feasible cover of the union must spend exactly its half-budget on each piece. Feasibility therefore factors for every \(X\), as does the alternating sum. If both sides are zero the identity holds directly.

Let \(F(a,b,k)\) be the sum of \(e_k(G)\) over all subgraphs of a *specified* \(K_{a,b}\). Counting ordered proper colorings with weight \(w\) gives
\[
 \boxed{\binom{2k}k F(k,k,k)=\sum_{i=0}^{2k}\binom{2k}i D_iD_{2k-i}.}
\]
Indeed, on a contributing graph fix one proper coloring. Flipping the colors on a subset \(U\) gives a proper coloring exactly when no edge leaves \(U\), and each coloring arises once. Summing instead over such \(U\) now gives the right side by multiplicativity. The endpoint terms are \(2D_{2k}\) when \(k>0\), so this determines the next correction by exact division by two.

### Counting the colored graphs

Write \(B(a,b,k,x,y)\) for the count on two specified sides with \(x,y\) specified labels forbidden in the cover on the respective sides. Then \(F\) is the double sum of \(B\) with weights \((-1)^{x+y}\binom ax\binom by\). For \(x>0\), choosing the neighbors of a forbidden left label gives
\[
 B(a,b,k,x,y)=\sum_{j=0}^{\min(k,b-y)}\binom{b-y}j
       2^{(a-1)j} B(a-1,b-j,k-j,x-1,y).
\]
If only the right side has forbidden labels, exchange sides. With \(x=y=0\) and \(k\ge\min(a,b)\), every one of the \(2^{ab}\) graphs qualifies. Otherwise \(2k<a+b\), so Wave 1 cancellation gives \(F=0\) graph by graph. Isolate the empty term to compute \(B(a,b,k,0,0)\). This finishes the bipartite recursion with no graph enumeration. There are \(O((n+1)^5)\) entries and at most \(O((n+1)^2)\) summands per entry. Counts, signed sums and intermediate products have \(O((n+1)^2)\) bits by the graph and subset bounds. All diagonal corrections through \(n\) take polynomial bit time.

## 3. A smaller search for the strict interior

Call a label active if it belongs to some independent set of size at least \(r\). Let \(R\) be their set and \(m=|R|\).

**Pruning theorem.** If \(e_k(G)\ne0\), then \(m\ge 2r\).

Indeed, there must be a qualifying witness. Every eligible cover contains \(V\setminus R\). A feasible \(X\) lies in \(R\), and on those \(X\) feasibility is exactly feasibility on \(G[R]\) with budget \(k-(n-m)=m-r\). The forced labels cover all other edges. If \(m<2r\), then \(2(m-r)<m\), so Wave 1 cancellation on \(R\) gives zero.

Branch in a fixed order on edge presence. At a prefix, treat undecided pairs as absent. Adding edges can only remove active labels, so a failed test prunes every extension. At depth \(j\) every surviving node is identified by a distinct graph passing the same test. Thus the number of nodes, including rejected children, is at most \(1+2(N+1)M\), where \(M\) counts graphs with at least \(2r\) active labels.

The bitset in `active_sum` starts with every subset of size at least \(r\). A present edge deletes exactly the subsets containing both endpoints. A label is active exactly when a surviving bit contains it. At a leaf, close the bitset downward by allowing deletion of each label in turn. This yields precisely the feasible \(X\). The difference of even and odd popcounts is the signed contribution, with no multiplicity from overlapping witnesses. Each node costs \(2^{O(n)}\) bit operations including mask manipulation.

## 4. Counting the survivors

We show
\[
 \log_2 M\ \le\ N-r^2+O(n^{3/2}\log(n+2))
\]
when \(2r\le n\) and \(r\ge 1\). The encoding below bounds the search tree. The implementation never has to find a largest sparse induced subgraph.

Take \(t=\lceil\sqrt n\rceil\) and \(q=\lceil n/t\rceil\). Choose a largest vertex set of induced maximum degree **less** than \(t\), of size \(s\). Since there is a witness, \(s\ge r\). Describing this set and listing all its internal edges costs \(O(nt\log(n+2))\) bits. If \(s\ge 2r\), this already saves at least \(\binom{2r}2\ge r^2\) pair positions. Otherwise start a set \(U\) with these \(s\) vertices.

**Growth.** While \(|U|<2r\) and some independent \(r\)-set adds \(d\ge t\) new vertices, record it and add those vertices. At most \(q\) sets are recorded at \(O(nq)\) bits total. The new forced nonedges number
\[
 \binom r2-\binom{r-d}2=rd-d^2/2-d/2.
\]
These positions are disjoint across steps, as each touches a newly added vertex. Let \(u=\min(|U|,2r)\) at termination. If the final step overshoots, credit only the saving for the smaller gain needed to hit \(2r\), using monotonicity for \(0\le d\le r\). Summing, and using \(\sum d_i^2\le(\sum d_i)^2\) for the credited gains, the initial set and growth save at least
\[
 s^2/2+r(u-s)-(u-s)^2/2-O(n)
\]
positions before paying the description costs.

**Outside vertices.** If \(u<2r\), choose \(2r-u\) active vertices outside \(U\). For each \(v\) there is an independent \(r\)-set containing \(v\), by shrinking a witness if necessary. It has fewer than \(t\) labels outside \(U\). Thus \(v\) has an independent set \(S\) of at least \(r-t\) nonneighbors inside \(U\). Encode \(G[U]\) first so it is available to the decoder.

For each such \(S\), start with a pool \(U\). While a vertex in \(S\) has at least \(t\) neighbors in the pool, record that vertex and remove all its neighbors from the pool. Independence keeps \(S\) in the pool. There are at most \(q\) recorded labels. The pool is determined by the records and \(G[U]\). In the final pool take \(C\) to consist of its vertices of degree less than \(t\) in the pool. It contains \(S\) and has induced maximum degree less than \(t\), hence \(c=|C|\le s\). Encoding the outside labels and their records costs \(O(nq\log(n+2))\) bits.

Put \(h=\max(0,r-t)\). The number of possible sets of nonneighbors on \(C\) is at most \(5^c/4^h\), since summing \(4^{|X|}\) over all \(X\subseteq C\) gives \(5^c\). The other \(u-c\) bits are unrestricted. Relative to \(u\) bits this saves at least
\[
 2h-c\log_2(5/2) \ \ge\ 2r-4s/3-2t
\]
bits per outside vertex, since \((5/2)^3<16\). This bound remains valid if negative. The counted pairs are disjoint for distinct outside vertices and from all internal pairs of \(U\). All remaining bits can be supplied literally.

**Quadratic estimate.** Up to the stated lower-order costs, the saving is
\[
 L(r,s,u)=s^2/2+r(u-s)-(u-s)^2/2+(2r-u)(2r-4s/3).
\]
It is concave in \(u\) on \([s,2r]\), so the minimum is at an endpoint. At \(u=2r\) it equals \(rs\ge r^2\). At \(u=s\) the excess over \(r^2\) is
\[
 \frac{(11s-14r)^2+2r^2}{66}\ge0.
\]
This proves the bound, including the case where growth alone reaches \(2r\). All vertex descriptions, sparse edge lists, ceilings and discarded linear terms fit in \(O(n^{3/2}\log(n+2))\) bits.

**Full running time.** A smaller strict interior call with \(m\le n,\ b\le k,\ b\le m\) has leading exponent \(m^2/2-(m-b)^2\). For \(m\le k\) this is at most \(k^2/2\). For \(k\le m\le n\le2k\), increasing \(b\) to \(k\) and then \(m\) to \(n\) can only increase this expression. Thus every call obeys the claimed global bound. There are polynomially many numerical states, and the prefix factors \(2^{O(n)}\) are absorbed. Wave 1 still handles \(k=o(n)\). For linear \(k\) the worst-case exponent remains quadratic.

## 5. Sharp obstruction for enumerating the remaining contributions

Let \(2\le r\) and \(2r<n\). Fix two disjoint independent sets \(A,B\) of size \(r\), and distinguish \(a\in A,\ b\in B\). Force \(a\) adjacent to all labels outside \(A\) and \(b\) adjacent to all outside \(B\). Partition the labels into \(r\) cliques as follows.

* One clique is \(\{a,b\}\).
* Each of the other \(r-1\) cliques contains a different pair from a bijection between \(A\setminus\{a\}\) and \(B\setminus\{b\}\). Distribute the \(n-2r\) remaining vertices as evenly as possible among these cliques.

Only the stated edges and nonedges are fixed. Every other pair can vary independently. Any independent set of size at least \(r\) must take one vertex per clique and in particular must use \(a\) or \(b\). The only possibilities are \(A,B\). The feasible subsets are their two power sets, whose intersection is just the empty set. Their signed sum is \(0+0-1=-1\) for **every** completion. This also shows that exactly two maximal witnesses meeting the threshold can leave a quadratic number of free edge bits.

The independent sides forbid \(2\binom r2\) edges. The distinguished labels require at most \(2n\) edges. The largest prescribed clique has size at most \(2+\lceil(n-2r)/(r-1)\rceil\), so all cliques together require \(O(n^2/r)\) edges. We obtain at least
\[
                  2^{N-r^2-O(n+n^2/r)}
\]
labeled graphs. For linear \(r\) this matches the upper bound on the leading exponent. For \(r=\lceil\sqrt n\rceil\) it approaches the original \(N\) exponent. Quotienting by isomorphism saves at most a factor of \(n!\). At the diagonal the call on \(2k-1,k\) already contains this obstruction with \(r=k-1\).

**The LP cannot separate these graphs.** Every nonempty independent set \(S\) has more than \(|S|\) neighbors. If it contains \(a\), it lies in \(A\) and sees at least \(n-r>r\) vertices. The case of \(b\) is symmetric. Otherwise choose a different vertex in each clique met by \(S\). These give \(|S|\) distinct neighbors, plus at least one of \(a,b\), since each label outside the distinguished clique is adjacent to at least one of them.

For any feasible half-integral cover, the zero labels form an independent set and every neighbor of a zero must be one. If there is a zero then there are strictly more ones than zeros and the cost exceeds \(n/2\). Without zeros, cost at most \(n/2\) forces every value to be one half. Thus the all-half optimum is unique, leaving all vertices in the same kernel class. Even the full fractional LP has this property. For a feasible fractional assignment \(x\in[0,1]^V\), put \(S_t=\{v:x_v<1/2-t\}\) and \(T_t=\{v:x_v>1/2+t\}\) for \(0<t<1/2\). The neighbors of \(S_t\) belong to \(T_t\). Integrating \(|T_t|-|S_t|\) gives the cost minus \(n/2\), strictly positive if any value is below half. Otherwise the claim is immediate.

This lower bound applies to listing contributing graphs, even after the LP partition or isomorphism grouping. It does not bound the time of a method that sums entire families together. In fact the displayed family itself has a simple aggregate contribution because its free pairs are explicit. A uniform solution needs a way to aggregate the strict interior more broadly.

## 6. Verification and scope

All nine Lean 4 files under `lean/` compile cleanly against Lean 4 + Mathlib with zero `sorry` and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`).

| File | Verified mathematics |
|---|---|
| `Counting.lean`, `Enumeration.lean` | Wave 1 cancellation, forced-label recurrence, count definition, base cases, and extension identities |
| `Diagonal.lean` | Support at equality, multiplicativity, and the coloring flip bijection |
| `Bipartite.lean` | Bipartite step, base, two-sided summation and table correctness |
| `Scalar.lean` | Binomial convolution, extraction of the diagonal correction and its relation to the full count |
| `Active.lean` | Active-label bound, downward closure of the search test, prefix count, exact filtered correction, and `main_correct` for the combined recurrence |
| `Packing.lean` | Small records for independent sets, degree and tail bounds, growth and quadratic estimates, monotonicity across base sizes |
| `Kernel.lean` | The two-witness test, negative correction, strict neighborhood expansion and uniqueness among half-integral assignments for the clique construction |

The Lean theorems concern the mathematical algorithms. The total encoding length and bit complexity in Section 4, the number of choices in Section 5, and the extension to arbitrary real LP assignments are proved here in prose. The Python and C++ executables and their timings are outside Lean.

### Numerical tests

* `verify_graphs.cpp` supplies the original direct enumeration through 7 and isomorphism-weighted two-label extensions through 10. The extension count accounts exactly for every labeled graph. The empty graph contributes one at size zero.
* `verify_active.cpp` independently computes the signed sums by appending **one** label to weighted prefixes up to size 9. Given an old independent set \(X\) and old nonneighbors \(A\) of the new label, an extension using the new label is possible exactly when \(X\subseteq A\). Its largest size is \(1+|X|+\alpha(A\setminus N[X])\). For a seed without the new label take the maximum of this size, if available, and the old optimum. The subset recurrence for \(\alpha\) is `Enumeration.next`. The program also checks that every graph failing the active-label test has zero signed sum. At \(n=10,r=4\), it counted \(8174131162297\) retained graphs, \(541359198435\) nonzero contributions and signed sum \(-278942789757\).
* `verify_bip.cpp` exhausts all graphs in each specified bipartite host up to 10 labels. For each chosen left subset, the best completion on the right uses all its common nonneighbors. Maximizing over the allowed left subsets checks every forced prefix on both sides. All 9,009 entries, including the reverse orientations, passed.
* `verify_wave2.py` compares every \(k\) and every forced prefix with `count.py`, and every scalar result with the exhaustive reference. All 66 pairs through \(n=10\) passed. The literal Python edge search was also compared to the one-label enumeration through 7. For larger small cases the verifier regenerates the signed inputs with weighted prefixes. It checks the two extremal completions of every construction from Section 5 through 10. Adding edges can only remove independent sets and enlarge neighborhoods, so the tests cover all intermediate completions.
* Supplying \(f(11,6)\) from the existing Wave 1 reference table yields \(f(12,6)=1380599021452139892\), in agreement with that table. On a fresh correction cache, \(D_{20}=-94643908953525359664874594748305800\) took about 0.012 seconds and \(D_{40}\) took about 0.52 seconds. Full counts for \(k=5\) agreed with Wave 1 at \(n=20,24,40\), including \(f(20,5)=599009853663457091948461990334\). These timings do not establish feasibility of computing \(f(20,10)\).
