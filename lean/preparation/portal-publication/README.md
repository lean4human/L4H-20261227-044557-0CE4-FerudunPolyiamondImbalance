# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cell imbalance in triangular tilings by congruent polyiamonds

## Original statement

    For an integer $n\ge1$, take the equilateral triangle of side $n$ on the unit triangular grid. Partition its $n^2$ unit triangles into $n$ unlabelled pieces of $n$ cells each. The cells of each piece must be connected by paths across full edges. Any piece must be movable onto any other by a symmetry of the infinite triangular grid, allowing translations, rotations and reflections.
    
    In any such tiling, choose any piece. Let $u,d$ count its upward and downward cells and put $e=|u-d|$. Then
    $$e\mid n,\qquad e\equiv n\pmod 2,\qquad n/e\equiv n\pmod 2.$$
    In particular, no tiling exists for $n\equiv2\pmod 4$.

## Source or original work

    Alper Ferudun gave the argument by counting cells of each orientation.

## Definitions and assumptions

    All cells are used once. Pieces may be nonconvex and may have holes. No marked orientation is imposed on a piece.
