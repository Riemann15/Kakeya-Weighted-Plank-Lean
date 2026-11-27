# Weighted planks for the three-dimensional Kakeya problem

This Lean 4 module starts the formalization of Lemma 3.3 of
[The Kakeya maximal conjecture in three dimensions](https://github.com/openai/math/blob/main/preprints/The-Kakeya-maximal-conjecture-in-three-dimensions-September-23-2026/paper.pdf).

`WeightedSetEstimate R` states the standard half-open mesh case of the lemma.
It uses a finite set of indices, one positive real weight per index, and one
set of marked time bins per index. Distinct indices may carry identical traces
and different marks. The resolution is a positive integer, the trace is
sampled at bin centers, and the constant depends on the chart bound and target
loss. Fixed enlargements of the mesh cells are outside this formulation.

## Proved in this module

- A trace lies in a full-time plank exactly when both endpoints lie in it.
  Each coordinate in the moving plank frame is affine in time.
- For one index, each marked bin contributes a distinct mesh cell because the
  time-bin coordinate is recorded. Summing this cardinality inequality
  against nonnegative weights gives the crude incidence bound by total mass
  times the number of occupied cells.
- Given a weighted shading-volume bound and the two geometric volume
  comparisons, the common ball-volume factor cancels to give an incidence
  bound. The module proves this transfer with the volume comparisons as
  explicit hypotheses.
- The plank mass bound extends to widths above the resolution cutoff by
  partitioning both endpoint projections into unit bins in each oversized
  direction. Each bin label yields a plank with an affine center and
  admissible widths. The number of labels depends only on the uniform
  endpoint bound.
- On a bounded chart, this yields a total index mass bound of the form
  `C(R) * A * D^2` and proves Lemma 3.3 on every fixed bounded resolution
  interval. The interval estimate does not require a marking-density
  hypothesis.
- An admissible finite plank cover with a controlled sum of physical width
  products gives the convex-clustering bound.
- For a supplied sheared ellipsoid, endpoint containment produces a
  full-time plank. Endpoint disks give the lower spatial width cutoff,
  and spanning the two endpoint times forces the time semiaxis to be at
  least one half. The theorem `convexClustering_of_ellipsoid` constructs
  the clipped plank cover and proves the weighted clustering inequality
  from the stated semiaxis-product and tube-volume comparisons.

- Explicit open cubes of side `1/(2D)` at the marked trace points
  are pairwise disjoint within one trace. Their union has volume equal
  to the number of marks times the single-cube volume. Each cube lies
  in the coordinate Euclidean tube of radius `1/(2D)` about the trace
  segment, stated as a squared distance bound. If the tube volume is at
  most `L/D²`, the lower bound on the number of marks gives relative
  shading volume at least `D^(-η)/(8L)` for positive `L` and tube volume.
- All marked cubes lie in the union of enlarged occupied cells of
  side `3/(2D)`. The aggregate shading volume is at most 27 times
  the single-cube volume times the number of occupied cells. The theorem
  `incidence_le_of_markedBox_volume` uses this comparison to turn a
  weighted volume estimate for these shadings into an incidence bound.

## Remaining proof of Lemma 3.3

The main estimate `WeightedSetEstimate` is presently a definition of a
proposition for arbitrary resolution. The bounded-resolution case is proved.
For large resolutions, the outstanding geometric step is constructing a
suitable enclosing ellipsoid for each relevant convex body and proving the
semiaxis-product bound by its volume. The marked-box shadings need to
be connected to the tube model used by the existing set estimate. The main
analytic step is obtaining the weighted convex-clustering bound of Lemma 3.2 from the unweighted
set estimate of Theorem 3.1. The latter step must preserve repeated indices
and their weights through the sampling and deduplication argument.

## Build

From this directory, with elan installed:

```sh
lake update
lake exe cache get Mathlib/Analysis/InnerProductSpace/PiL2.lean Mathlib/Algebra/Order/Floor/Ring.lean Mathlib/Analysis/SpecialFunctions/Pow/Real.lean Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean Mathlib/Tactic.lean
lake build
```

Lean and mathlib are pinned in `lean-toolchain` and `lakefile.toml`.
The source was checked with `lake env lean KakeyaWeightedPlank.lean`
in an environment with that pinned mathlib. The printed axiom closures
for the principal proved results contain only `propext`,
`Classical.choice`, and `Quot.sound`.

## Existing Lean results to reuse

Project Numina's [proof path](https://github.com/project-numina/kakeya-3d/blob/a26427e/PROOF-PATH.md)
identifies `KakeyaEstimateDimensionThree_pos`, a shaded-tube estimate
with convex nonconcentration and a fullness hypothesis. That is a closer
candidate for Theorem 3.1 than the final Hausdorff-dimension theorem.
An adapter would still need to align the tube shapes, volume normalization,
and the sticky input.

Numina also proves
[`Convex.exists_boundingBox`](https://github.com/project-numina/kakeya-3d/blob/a26427e/Kakeya/Thickness/BoundingBox.lean).
One route to the required plank enclosure is to bound the convex body by this
box, then enclose the box by an ellipsoid obtained by scaling its
axis-aligned unit ball by the box half-widths and a factor of `√3`.
This would give an enclosing ellipsoid of comparable volume without using
the existence of an extremal John ellipsoid. The current proof uses the
sheared form directly. An adapter must pass from the bounding-box construction
to that form and certify its volume bound.
