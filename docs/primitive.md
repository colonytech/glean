# glean mark primitive

the stem is the common prefix of two proofs. follow its centerline to the point `p`. either loop leaves that point along the stem's tangent. one turn brings you back to the same point with the same direction. the other continuation starts there too.

## construction

use a 512 × 512 square with the origin at the upper left. set the half-width `h = 20` and the fork `p = (256, 167.5)`.

- place the two centers at `p ± (4h, 0)`. their distance is `8h`. the circles of radius `4h` touch at `p` and share the vertical tangent `x = 256`.
- give each circle a band of width `2h`. the inner radius is `3h` and the outer radius is `5h`.
- run a stem of width `2h` from `p` down to `y = 444.5`. take the union of the two bands and the stem. each inner circle touches one side of the stem at its top.
- the outer circles meet above the fork at `(256, 107.5)`. each center is `4h` across and `3h` down from this crossing. the outer arcs meet the sides of the stem at `(236, 247.5)` and `(276, 247.5)`. each of these points is `3h` across and `4h` down from its center. both cuts follow `3² + 4² = 5²`.

## frame

the ink spans `x = 76…436` and `y = 67.5…444.5`. the box measures 360 × 377 and centers on `(256, 256)`. one closed outer contour and two counterwound circular holes form a single path. the light and dark files differ only in fill.
