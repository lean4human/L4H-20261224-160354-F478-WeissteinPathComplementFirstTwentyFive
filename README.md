# The first twenty-five orientable genera of path complements

## Original statement

Let $G_n$ have vertices $1,\ldots,n$, with $i$ and $j$ adjacent exactly when $|i-j|>1$. Thus $G_n$ is obtained from $K_n$ by deleting the edges of a spanning path. Write $a(n)$ for the least genus of a closed connected orientable surface in which $G_n$ embeds without crossings. The values of $a(1),\ldots,a(25)$ in order are

$(0,0,0,0,0,0,1,1,2,3,3,5,6)$

$(7,9,11,13,15,17,20,23,25,28,32,35)$.

Put $B(n)=\left\lceil\frac{n^2-9n+14}{12}\right\rceil$. For $1\le n\le25$ the values $a(n)$ and $B(n)$ differ exactly at $n=1,7,10$.

## Source or original work

Eric W. Weisstein supplied the table and its extension. He reports exact computations and the use of equality cases for cycle complements. L-sky’s work in Open Math Agents pull request 302905 establishes genus three at order ten. From order eight it attains the Euler bound for residues zero, four, five, eight and nine modulo twelve, and for orders twelve times a positive integer plus one when that integer is not divisible by three. These proofs cover exactly eleven entries of the table, at orders 8, 9, 10, 12, 13, 16, 17, 20, 21, 24 and 25.

## Definitions and assumptions

Use the ordinary simple path on $n$ vertices. The surface is orientable, with genus $0$ for the sphere. The endpoints of the path are not joined by a further deleted edge.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

The orientable genus of the complement of a path

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A393/A393289.seq

Paper 6b2b079c5291bc5a93a92ecc / 5 / root

SHA-256: 677ee2ceaf48176a1eb370dc4f5cce570401758eeb6b7d274ce8b5c79a0e7f82

OEIS A393289, revision 27, lines 2 to 4, the twenty-five genera and the comparison with the ceiling expression

%S A393289 0,0,0,0,0,0,1,1,2,3,3,5,6,7,9,11,13,15,17,20,23,25,28,32,35
%N A393289 Genus of the n-path complement graph.
%C A393289 Known a(n) agree with the Euler lower bound ceil((n^2 - 9 n + 14)/12) except for n = 1, 7, 10.
