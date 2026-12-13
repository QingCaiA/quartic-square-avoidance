# Two local criteria for avoiding a rainbow square at maximum degree four

QingCaiA · 13 December 2026 · [Provenance](NOTICE.md) · [Formal statements](CLAIMS.md) · [Literature comparison](PRIORITY.md)

**Abstract.** Suppose every square in a finite simple graph of maximum degree at most four meets a vertex of degree two. A proper edge-colouring avoiding rainbow squares exists exactly when the graph contains no $K_{2,4}$. In the positive case thirteen colours suffice. The proof synchronizes the two rows of every set of common neighbours, then bounds the cost of reusing a label by counting *both* endpoints of each copy. A second theorem covers graphs in which each edge belongs to at most two squares and the cone over a four-vertex path is absent. Here fifteen colours suffice, with an extension theorem over arbitrarily precoloured square-separated parts. We give a common deletion criterion, classify minimal forcing graphs in the resulting class and derive conditions on obstructions to a uniform bound. The unrestricted degree-four question remains open in this work.

## 1. The parameter and the boundary

All subgraphs are ordinary, so chords are allowed. Write $p(G)$ for the least available palette size for a proper edge-colouring avoiding a rainbow $C_4$, with value $\infty$ if no such colouring exists. We only test positive palette sizes. Unused labels are allowed. On a square $xyzw$ properness leaves precisely the condition
$$
c(xy)=c(zw)\quad\text{or}\quad c(yz)=c(wx).
$$
A graph with $p(G)=\infty$ is called forcing. We speak of edge-minimal forcing on the support of the edge set, discarding isolated vertices.

[Gilboa and Hefetz, Proposition 1.5 and §5](https://arxiv.org/pdf/1507.07381#page=8) give degree four for the first forcing host and ask about the cost of testing a bounded number of extra colours in general. A [previous construction](https://github.com/QingCaiA/square-palette-threshold/tree/528bb918a1a362f15bdf359455253a77ea50c405) realizes arbitrarily large finite $p$ at degree five, gives $p\le5$ at degree at most three and exhibits $p=6$ at degree four. Its ten-vertex cell already has a degree-five vertex. Its separate 15-vertex construction transports an unordered pair of colours, using two edges at each terminal. The input there is a triangle of such blocks. The three incident comparisons make the pairs pairwise disjoint. This argument supplies a lower bound of six for any proposed universal constant at degree four, without a mechanism for freely branching a signal within that budget.

The present question is whether
$$
\sup\{p(G)\mid \Delta(G)\le4,\ p(G)<\infty\}<\infty .
$$
Our main results give two sufficient structural conditions and a reduction. We do not equate high finite values with forcing.

**Theorem 1.** Let $\Delta(G)\le4$ and suppose the subgraph induced by vertices of degree at least three contains no square. Then the following are equivalent.

1. Some proper edge-colouring, with colours in any set, avoids rainbow squares.
2. Every two distinct vertices have at most three common neighbours.
3. There is such a colouring with at most thirteen colours.

The hypothesis refers to degrees in $G$ itself. Equivalently, every square meets a degree-two vertex. The theorem allows edges in many squares and triangles among the high-degree vertices.

**Theorem 2.** Let $\Delta(G)\le d$. Suppose each edge lies in at most two squares and there is no subgraph consisting of a vertex joined to all vertices of a path on four distinct other vertices. Then
$$
 p(G)\le L(d)=1+2(d-1)_+ +4(d-2)_+,
$$
where $s_+=\max(s,0)$. In particular $L(4)=15$. The load bound two is sharp for guaranteeing existence even for triangle-free graphs of maximum degree four. No optimality of the palette constants is asserted.

Sections 4–5 give the list and extension versions and a classification on a larger class. Section 6 explains the remaining obstruction.

## 2. Rows of common neighbours

**Necessity in Theorem 1.** Fix poles $x,y$ and a common neighbour $v$. Each other common neighbour $w$ must satisfy $c(xv)=c(yw)$ or $c(yv)=c(xw)$. Each equality can hold for at most one $w$ by properness. This is the familiar $K_{2,4}$ obstruction. It uses no degree bound.

**Removing adjacent low vertices.** Call a vertex small if it has degree at most two. If $uv$ joins two small vertices, delete only $uv$. The hypotheses pass to the subgraph. There is at most one square through $uv$, since each endpoint has at most one further neighbour. If present, give $uv$ the colour of its opposite edge. Both incident old edges already avoid that colour. Otherwise avoid the at most two colours on those incident edges. This works with thirteen labels. Induction on the number of edges thus reduces the positive direction to the case where small vertices form an independent set. The edge deletion is important. It retains any old constraints on the other three sides.

**Picking a reference column.** Call the other vertices large. For each unordered pair $x,y$ of distinct large vertices with a common neighbour, choose one reference column $b=b(x,y)$. If any common neighbour is large, choose it. It is unique in that case, since two large common neighbours would give a square of large vertices. Otherwise choose any common neighbour. There are at most two remaining columns. Every such column $v$ is small, with neighbours exactly $x,y$. Hence it belongs as a remaining column to a unique unordered pair. Neither reference edge $xb,yb$ can be modified by another pair. If $b$ is large both endpoints are large. If it is small its two neighbours determine the pair.

Use two disjoint sets of formal labels, $M_{ij}$ and $P_{ij}$, each indexed by unordered vertex pairs. Each edge $ij$ initially has $M_{ij}$. Only the two edges at each remaining column will be changed. In the following table each entry is the label on the edge in its row and column.

| Row | Reference $b$ | Extra $v$ with $D(x,y,v)$ true | Extra $w$ with $D(x,y,w)$ false |
|---|---|---|---|
| $x$ | $M_{xb}$ | $M_{yb}$ | $P_{xy}$ |
| $y$ | $M_{yb}$ | $P_{xy}$ | $M_{xb}$ |

With one extra column use just one of the last two columns. No choice is needed when there are none.

**Switch rule.** Order all vertices once and view this order also cyclically.

* With two extra columns $v,w$, let $D(x,y,v)$ mean that $x<y$ and $v<w$ have the same truth value. Use the reverse comparison for $w$.
* With just $v$, let $D(x,y,v)$ mean that $x,y,b(x,y)$ occur in that cyclic order.

Exchanging $x,y$ reverses the truth value. In the two-extra case exchanging columns also reverses it. The last two columns therefore agree on a diagonal in the private label. Each agrees with the reference column on a diagonal in an original label. Each square has a small vertex, whose two neighbours are large by independence. Using those neighbours as poles proves avoidance for every square.

**The only cross-pair collision.** At a small vertex the entries are different by construction. At a large $x$, unmodified edges have distinct labels incident with $x$. A copied original label $M_{yb(x,y)}$ has neither index equal to $x$. Private labels are distinct across different pairs. Within a fixed pair the two extras have opposite switches. A remaining collision would therefore have to be between two copied labels at $x$, for different partners $y,z$. Equality of the unordered indices forces
$$
 b(x,y)=z,\qquad b(x,z)=y.
$$
Thus $x,y,z$ form a triangle of large vertices. The two copies come from small vertices $v,w$ with neighbour sets $\{x,y\},\{x,z\}$ respectively. They are distinct, and $y,z,v,w$ exhaust the neighbours of $x$. Neither pair can have another extra column. Indeed that column would be small and have one of the two prescribed neighbour sets, which excludes the other extra vertex. Consequently the two switches test the opposite cyclic orders $(x,y,z)$ and $(x,z,y)$. They cannot both copy to $x$. This proves properness.

Choosing independent orientations can fail even when every pair separately has a valid table. The common cyclic order prevents precisely this conflict. The degree-four hypothesis enters the exhaustion step. No claim is made that the same rule works without it.

## 3. Why thirteen labels suffice

For a matching $F$ of edges let $\partial F$ consist of edges meeting a member of $F$ and different from that member. Count each edge only once. We will choose a new label for a whole matching at a time. A partition into matching classes with $|\partial F|<q$ for each class can be recoloured greedily with $q$ labels, keeping every class monochromatic. This preserves every equality used on a square. The deletion version is proved in §5.

A private label $P_{xy}$ meets $\{x,y\}$ on every occurrence. Its matching has size at most two, giving a boundary of at most twelve.

Fix an original label $M_{ij}$ that occurs. Then $ij$ is an edge. Each occurrence other than $ij$ itself is an edge $ab$ with $b$ small, where, after interchanging $i,j$ if necessary, $ijab$ is a square. The endpoints of each such copy lie in
$$
 U=(N(i)\setminus\{j\})\cup(N(j)\setminus\{i\}).
$$
We have $|U|\le6$. **Both endpoints are consumed by every copy** and no two copies meet. There are at most three copies. Counting only one endpoint gives a weaker estimate.

Start with the at most six edges meeting $ij$ other than $ij$. For a copy $ab$, the only other edge at $b$ is $bi$, already counted. At $a$ the edge $aj$ was counted, and $ab$ itself is excluded. At most two new edges remain. Thus $|\partial F|\le 6+3\cdot2=12$. This also bounds the union if the edge $ij$ is merely included as a reference in the count. Greedy recolouring finishes Theorem 1, with the earlier deletions restored in reverse order. $\square$

## 4. Choosing opposite pairs

A *link* is one of the two possible opposite-edge pairs of a square, recorded together with the other pair. A link and its mate belong to the same square. For instance, the two links of $xyzw$ have first pairs $\{xy,zw\}$ and $\{yz,wx\}$, respectively. This convention distinguishes two choices that happen to have identical first pairs in different squares. Join distinct links when their first pairs share a host edge. At load at most two every link has at most two neighbours.

**Selection lemma, after Haxell, Szabó and Tardos.** One can choose one link per square so each selected link meets at most one other selected link. This is the incidence case of [Corollary 4.3](https://page.mi.fu-berlin.de/szabo/PDF/bounded.pdf#page=16). Here is a proof to specify exactly what the selection guarantees.

Assign each twice-used host edge to one of its two containing links, with no link assigned twice. Hall's condition follows by counting the two incidences per edge against capacity two per link. Process one pair of mates per step. Select one link and discard its mate. If the selected link has a neighbour in an unprocessed pair, discard such a neighbour and immediately select its mate at the next step. Prefer the neighbour through an edge assigned to the selected link. If there is no available neighbour, start arbitrarily.

If $x,y$ are selected neighbours and $y$ is later, $x$ rejected some other neighbour, and their shared edge had to be assigned to $y$. Suppose $x$ has two selected neighbours. Neither could be later, because a later one would require a third, rejected neighbour. But if both were earlier, the two shared edges would both be assigned to $x$. They are distinct because a host edge lies in at most two links. This proves the lemma.

**Why the classes are matchings.** Generate equality by the selected links. Each class is a singleton, one link, or the union of two meeting links. It has at most three edges and a central edge linked to each of the others. The selection lemma alone does not imply that the outer edges are disjoint.

Write two selected links with common edge $xy$ using the squares $xyzw$ and $xyuv$. If $z=u$ and $w\ne v$, the third square $xwzv$ is present. One of its choices meets the first selected link at $zw$, the other meets the second at $zv$. Neither third choice contains $xy$. Either selection therefore gives one of the first two links a second selected neighbour, impossible. The case $w=v$ follows by reversing the orientations. This is where it matters that every square is tested. If $z=v$ and $w\ne u$, the vertex $z$ is adjacent to all four vertices of the path $wxyu$. Those four vertices are distinct and different from $z$. This is precisely the forbidden fan. The other cross coincidence is symmetric. If the outer edges coincide as unordered edges there is nothing to check. The classes are matchings.

**Counting and lists.** At a central edge at most $2(d-1)_+$ other edges are incident. At each of the at most two outer edges there are two connecting sides to the centre, already counted. At most $2(d-2)_+$ additional edges are contributed by each. This gives $|\partial F|\le L(d)-1$, proving Theorem 2. The argument works also for lists if every matching of at most three edges with a centre opposite every other member in some square has at least $L(d)$ labels in the intersection of its lists. Singleton matchings are included. No assertion about arbitrary lists of size $L(d)$ is intended.

For sharpness of the load guarantee, $K_{2,4}$ is triangle-free, has maximum degree four, and every edge lies on three squares. It is forcing by §2. This example addresses existence alone.

## 5. Extension and an iterated criterion

**Theorem 3.** Take a spanning subgraph $R\subseteq G$ and partition the edges outside $R$ into matchings $F$. Suppose every square not wholly in $R$ has a pair of opposite edges in one of these matchings. If every such matching has $|\partial_G F|<q$, every prescribed proper avoiding colouring of $R$ from $q\ge1$ labels extends to $G$ with the same labels.

Indeed, preserve all old edge colours and consider the new matching classes in any order. At each step fewer than $q$ edges meet the class, so give it a label missing on these previously coloured neighbours. There is no internal conflict. The square condition covers even squares crossing the boundary. Restriction proves the converse existence implication. The formal relation also has singleton classes on old edges and nonedges. They have no cost requirement.

In particular, partition the edges into $R$ and $T$, with every square wholly on one side. Vertices may be shared without restriction. If $T$ satisfies the two local hypotheses of Theorem 2, apply its selection to $T$ and count the boundary in the full graph. Its connecting sides still give the same savings. With $\Delta(G)\le4$, every old colouring from $q\ge15$ labels extends. A separate forced use of fresh colours at each layer is unnecessary.

**Theorem 4.** Suppose $\Delta(G)\le4$ and a finite sequence of deletions as in Theorem 3, each with boundary at most fourteen in the current graph, ends at a graph satisfying the structural hypothesis of Theorem 1. Then
$$
 p(G)<\infty\quad\Longleftrightarrow\quad K_{2,4}\not\subseteq G
 \quad\Longleftrightarrow\quad p(G)\le15 .
$$
Indeed the absence of the block passes downwards. Apply Theorem 1 and then extend in reverse. Conversely the block always forces. The bare deletion sequence preserves feasibility for every fixed $q\ge15$ and extends every prescription on the final graph, irrespective of that graph's structure.

Within this class a graph is minimal forcing on its support exactly when its edge relation is a $K_{2,4}$. Any forcing member contains the block, which already forces. Any proper subgraph of the block satisfies the low-vertex hypothesis and cannot contain another full block. Only the two poles can have four neighbours, so seeing four common neighbours there would restore all eight edges. This proves minimality even among unrestricted subgraphs.

## 6. What a remaining obstruction must do

For each $q\ge15$, if a graph with finite $p>q$ exists at maximum degree four, minimize the edge count among its subgraphs failing at $q$. This minimum still admits unrestricted avoidance by restriction. It has no $K_{2,4}$ and has a square all of whose vertices have degree at least three. It has no proper deletion of the kind in Theorem 4. Every nonempty set of edges separated from its complement in the sense that no square uses both sets contains a fan or an edge on at least three squares, measured within that set. Otherwise the prescribed colouring of the complement supplied by minimality would extend. These conclusions apply to finite high thresholds, independent of the example below.

**The other side of the structural hypothesis.** Let $x,y,z$ be three vertices, with $x,y$ sharing columns $a,b,u$ and $x,z$ sharing $a,b,v$, with distinct $a,b,u,v$. In the first triple $c(ya)$ must be $c(xb)$ or $c(xu)$. Otherwise the two squares through $ya$ force $c(xa)$ simultaneously on $yb$ and $yu$. Similarly $c(zb)$ must be $c(xa)$ or $c(xv)$. These lists are disjoint by properness. The same holds for $yb$ and $za$. The square on rows $y,z$ and columns $a,b$ is rainbow, a contradiction.

Taking just the indicated edges gives $K_{3,4}$ minus two independent edges. It is triangle-free with maximum degree four and no $K_{2,4}$. It is forcing. Thus the common-neighbour test would fail without a structural assumption. We use this seven-vertex graph as a boundary check and claim no priority for the example. It does not produce a large **finite** $p$.

The two proofs stop for different reasons. A square of large vertices may give one pair of poles two large columns, so the reference choice in §2 can no longer leave all modifications at degree-two vertices. And when an edge belongs to three squares the links through it alone already form a triangle in the meeting graph. Additional neighbours through the other end of a link can violate the degree-two hypothesis used in §4. The results give neither a uniform bound in these remaining configurations nor an unbounded sequence of finite thresholds.
