# Cell imbalance in triangular tilings by congruent polyiamonds

## Original statement

For an integer $n\ge1$, take the equilateral triangle of side $n$ on the unit triangular grid. Partition its $n^2$ unit triangles into $n$ unlabelled pieces of $n$ cells each. The cells of each piece must be connected by paths across full edges. Any piece must be movable onto any other by a symmetry of the infinite triangular grid, allowing translations, rotations and reflections.

In any such tiling, choose any piece. Let $u,d$ count its upward and downward cells and put $e=|u-d|$. Then
$$e\mid n,\qquad e\equiv n\pmod 2,\qquad n/e\equiv n\pmod 2.$$
In particular, no tiling exists for $n\equiv2\pmod 4$.

## Source or original work

Alper Ferudun gave the argument by counting cells of each orientation.

## Definitions and assumptions

All cells are used once. Pieces may be nonconvex and may have holes. No marked orientation is imposed on a piece.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Congruent polyiamond tilings of an equilateral triangle

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A397/A397706.seq

Paper 6b2e5b0ba3bf4a321ae9232c / 3 / root

SHA-256: e70f3461006a2564d86020eb0f0d8b250d2c09fa6b95bba556471b593b9c26b5

Alper Ferudun, OEIS A397706, revision fifty-five, lines four to seven, imbalance divisor, parity and obstruction.

%N A397706 Number of ways to tile an equilateral triangle of side n in the triangular grid with n congruent polyiamonds, up to rotation and reflection of the triangle.
%C A397706 The triangle of side n consists of n^2 unit triangles, so each of the n pieces is an n-iamond. The pieces are congruent, i.e., each can be moved onto any other by a rotation, reflection and translation of the grid.
%C A397706 A399345 gives the number of tilings of the fixed triangle, not reduced for symmetry. For n = 3, 12, 24 and 27 no tiling has a reflection symmetry, and 2, 94, 8 and 17466 tilings, respectively, have 3-fold rotational symmetry.
%C A397706 a(n) = 0 for n == 2 (mod 4). Proof: the triangle contains n(n+1)/2 upward and n(n-1)/2 downward unit triangles. Let a piece have u upward and d downward unit triangles, so u+d = n. Suppose k of the n copies are placed by grid isometries that preserve the upward/downward classes; the other n-k copies interchange them. Counting upward triangles gives k*u + (n-k)*d = n(n+1)/2, and counting downward ones gives k*d + (n-k)*u = n(n-1)/2, so (2k-n)*(u-d) = n. Hence e = |u-d| divides n, and e and n/e both have the same parity as n. If n == 2 (mod 4), both e and n/e would be even, implying 4 divides n, a contradiction.
