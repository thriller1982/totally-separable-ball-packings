module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Basic

open MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace CubePacking

public abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

@[expose] public def cube (d : ℕ) : Set (Space d) :=
  WithLp.ofLp ⁻¹' Set.Icc (fun _ => -(9/8 : ℝ)) (fun _ => 9/8)

variable {d N : ℕ}

/-- One normal isolates ball i. The strict interior clauses allow tangency. -/
@[expose] public def Isolates (x : Fin N → Space d) (i : Fin N) (u : Space d) (t : ℝ) : Prop :=
  u ≠ 0 ∧
  (∀ z ∈ closedBall (x i) 1, t ≤ ⟪u, z⟫) ∧
  (∀ j, j ≠ i → ∀ z ∈ closedBall (x j) 1, ⟪u, z⟫ ≤ t) ∧
  ∀ j, ∀ z ∈ interior (closedBall (x j) 1), ⟪u, z⟫ ≠ t

/-- At step i, split just R i. The positive piece is a final cell,
and the negative piece is the next remainder. The last remainder is
itself a final cell. Both children contain balls whenever a cut is made. -/
@[expose] public def Successive (Q : Set (Space d)) (x : Fin N → Space d) : Prop :=
  ∃ R : ℕ → Set (Space d), R 0 = Q ∧
    ∀ i : Fin N, Convex ℝ (R i.val) ∧
      (∀ j : Fin N, i ≤ j → closedBall (x j) 1 ⊆ R i.val) ∧
      (i.val + 1 < N → ∃ u : Space d, ∃ t : ℝ, u ≠ 0 ∧
        R (i.val + 1) = R i.val ∩ {z | ⟪u, z⟫ ≤ t} ∧
        Convex ℝ (R i.val ∩ {z | t ≤ ⟪u, z⟫}) ∧
        closedBall (x i) 1 ⊆ R i.val ∩ {z | t ≤ ⟪u, z⟫})

/-- The finite cube bound and the successive-cut bound fail in every
dimension at least 1024, with an explicit exponential margin. -/
public theorem counterexamples (d : ℕ) (hd : 1024 ≤ d) :
    ∃ N : ℕ, 1 < N ∧ ∃ x : Fin N → Space d,
      (∀ i, closedBall (x i) 1 ⊆ cube d) ∧
      (∀ i j, i ≠ j → Disjoint (closedBall (x i) 1) (closedBall (x j) 1)) ∧
      (∀ i, ∃ u t, Isolates x i u t) ∧
      Successive (cube d) x ∧
      volume (cube d) = ENNReal.ofReal ((9/4 : ℝ)^d) ∧
      (volume (cube d)).toReal < 2^d * (N : ℝ) ∧
      (256/243 : ℝ) ^ ((d : ℝ)/4) < 2^d * (N : ℝ) / (volume (cube d)).toReal := by
  sorry

end CubePacking
end
