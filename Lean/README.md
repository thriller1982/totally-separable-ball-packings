# Cube packing formalization

The target is `CubePacking.counterexamples` in Solution.lean. It formalizes the theorem and the unit-radius successive cuts in the [source preprint](https://doi.org/10.5281/zenodo.25834315).

## Check

Run in this directory with Lean 4.37.0 and the checked-in Lake manifest.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Audit.lean
```

Challenge is a standalone specification with one intentional placeholder. Solution never imports it. The proof and the fixed definitions have no placeholders. The root verification script compares the definitions and statement before checking the axiom lists. Comparator targets the complete theorem, with no definition holes.

## Reading the proof

* Code.lean chooses a maximal binary code. With A agreements, the weight is 3^A. Summing over all words gives 4^d per centre. Every word agrees with some centre in more than 3d/4 places. Raising the resulting inequality to the fourth power avoids rounding assumptions on d.
* Geometry.lean works in EuclideanSpace over Fin d. The normal is the centre itself. The threshold 3d/256 gives equal lower bounds d/256 on both projection margins. The normal has norm sqrt(d)/8, at most d/256 when d ≥ 1024. Equality allows tangency but excludes all ball interiors.
* The cube is the inverse image of a coordinate interval under the volume-preserving map WithLp.ofLp. The conclusion gives its measure before converting to a real number.
* Successive uses remainders R 0 through R (N-1). Each of the first N-1 cuts takes the two closed half-space intersections of one convex remainder. One piece contains ball i and the next remainder contains every later ball. Opposite closed half-spaces cover the parent, sharing only the cutting plane. Both pieces contain unit balls, so each cut is proper. The last remainder contains the final ball.
* Solution.lean indexes the code by Fin N and proves the strict real-power inequality. Audit.lean prints the six axiom lists.

The construction is existential, with no enumeration oracle. It concerns finite packings only. The Lean sources are licensed under CC BY 4.0. OpenAI Codex generated the formalization.
