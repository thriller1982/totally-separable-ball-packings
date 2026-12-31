module

public import Code
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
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

@[expose] public def center (c : Word d) : Space d :=
  WithLp.toLp 2 (fun i => if c i then (1:ℝ)/8 else -(1/8))

public lemma dot (c b : Word d) :
    ⟪center c, center b⟫ = (2 * (agree c b : ℝ) - d) / 64 := by
  rw [PiLp.inner_apply]
  have h (i : Fin d) : ⟪(center c) i, (center b) i⟫ =
      (2 * (if c i = b i then (1:ℝ) else 0) - 1) / 64 := by
    simp only [center, PiLp.toLp_apply, Real.inner_apply]
    cases c i <;> cases b i <;> norm_num
  simp only [h, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold agree
  push_cast
  rfl

public lemma sq_center (c : Word d) : ‖center c‖^2 = (d : ℝ)/64 := by
  rw [← real_inner_self_eq_norm_sq, dot]
  simp [agree]
  ring

public lemma inside (c : Word d) : closedBall (center c) 1 ⊆ cube d := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have h (i : Fin d) : |z i - (center c) i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (z - center c) i).trans hz
  have k (i : Fin d) := abs_le.mp (h i)
  change (∀ i, -(9/8 : ℝ) ≤ z i) ∧ ∀ i, z i ≤ 9/8
  constructor <;> intro i <;> specialize k i <;>
    simp only [center, PiLp.toLp_apply] at k <;> split at k <;> linarith

public lemma small_dot {c b : Word d} (h : 4 * agree c b ≤ 3 * d) :
    ⟪center c, center b⟫ ≤ (d : ℝ) / 128 := by
  have h' : 4 * (agree c b : ℝ) ≤ 3 * d := by exact_mod_cast h
  rw [dot]
  linarith

public lemma apart (hd : 1024 ≤ d) {c b : Word d} (h : 4 * agree c b ≤ 3 * d) :
    Disjoint (closedBall (center c) 1) (closedBall (center b) 1) := by
  have hd' : (1024:ℝ) ≤ d := by exact_mod_cast hd
  refine Set.disjoint_left.mpr ?_
  intro z hz hw
  have aux : dist (center c) (center b) ≤ 2 := by
    rw [mem_closedBall, dist_comm] at hz
    rw [mem_closedBall] at hw
    linarith [dist_triangle (center c) z (center b)]
  rw [dist_eq_norm] at aux
  have H := pow_le_pow_left₀ (norm_nonneg _) aux 2
  rw [norm_sub_sq_real, sq_center, sq_center] at H
  linarith [small_dot h]

public lemma isolates_center (hd : 1024 ≤ d) (w : Fin N → Word d)
    (hw : ∀ i j, i ≠ j → 4 * agree (w i) (w j) ≤ 3 * d) (i : Fin N) :
    Isolates (fun j => center (w j)) i (center (w i)) (3 * (d:ℝ)/256) := by
  let u := center (w i)
  have hd' : (1024:ℝ) ≤ d := by exact_mod_cast hd
  have hs : ‖u‖^2 = (d:ℝ)/64 := sq_center _
  have hn : 0 < ‖u‖ := by nlinarith [norm_nonneg u]
  have hu : ‖u‖ ≤ (d:ℝ)/256 := by
    have h4 : 4 ≤ ‖u‖ := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) hn.le]
  have hi : ⟪u,center (w i)⟫ = (d:ℝ)/64 := (real_inner_self_eq_norm_sq u).trans hs
  have hj (j : Fin N) (h : j ≠ i) :
      ⟪u,center (w j)⟫ ≤ (d:ℝ)/128 := small_dot (hw i j h.symm)
  have proj (j : Fin N) (z : Space d) :
      |⟪u,z⟫ - ⟪u,center (w j)⟫| ≤ ‖u‖ * dist z (center (w j)) := by
    rw [dist_eq_norm, ← inner_sub_right]
    exact abs_real_inner_le_norm _ _
  have weak (j : Fin N) (z : Space d) (hz : z ∈ closedBall (center (w j)) 1) :=
    abs_le.mp ((proj j z).trans (mul_le_of_le_one_right hn.le (mem_closedBall.mp hz)))
  change Isolates _ _ u _
  refine ⟨norm_pos_iff.mp hn, ?_, ?_, ?_⟩
  · intro z hz
    linarith [(weak i z hz).1]
  · intro j h z hz
    linarith [(weak j z hz).2, hj j h]
  · intro j z hz
    rw [interior_closedBall _ one_ne_zero, mem_ball] at hz
    have H := abs_lt.mp ((proj j z).trans_lt (mul_lt_of_lt_one_right hn hz))
    by_cases h : j = i
    · subst j; exact ne_of_gt (by linarith [H.1])
    · exact ne_of_lt (by linarith [H.2, hj j h])

public lemma convex_cube (d : ℕ) : Convex ℝ (cube d) := by
  exact (convex_Icc (fun _ : Fin d => -(9/8 : ℝ)) (fun _ => 9/8)).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

public lemma measure_cube (d : ℕ) : volume (cube d) = ENNReal.ofReal ((9/4 : ℝ)^d) := by
  unfold cube
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  norm_num [Finset.prod_const, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 9/4)]

public lemma cut_sequence (x : Fin N → Space d) (inc : ∀ i, closedBall (x i) 1 ⊆ cube d)
    (sep : ∀ i, ∃ u t, Isolates x i u t) : Successive (cube d) x := by
  choose u t ht using sep
  let R (k : ℕ) : Set (Space d) :=
    {z | z ∈ cube d ∧ ∀ i : Fin N, i.val < k → ⟪u i,z⟫ ≤ t i}
  have base : R 0 = cube d := by ext; simp [R]
  have step (i : Fin N) : R (i.val+1) = R i.val ∩ {z | ⟪u i,z⟫ ≤ t i} := by
    ext z
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨⟨hz, fun j hj => h j (by omega)⟩, h i (by omega)⟩
    · rintro ⟨⟨hz,h⟩,hi⟩
      refine ⟨hz, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst j; exact hi
      · exact h j (by omega)
  have cv (k : ℕ) (hk : k ≤ N) : Convex ℝ (R k) := by
    induction k with
    | zero => rw [base]; exact convex_cube _
    | succ k ih =>
      let i : Fin N := ⟨k,hk⟩
      rw [show R (k+1) = _ from step i]
      exact (ih (by omega)).inter (convex_halfSpace_le
        ((innerₗ (Space d) (u i)).isLinear) (t i))
  have kept (i j : Fin N) (hij : i ≤ j) : closedBall (x j) 1 ⊆ R i.val := by
    intro z hz
    exact ⟨inc j hz, fun k hk => (ht k).2.2.1 j (by omega) z hz⟩
  refine ⟨R, base, fun i => ⟨cv _ i.isLt.le, kept i, fun _ => ?_⟩⟩
  exact ⟨u i,t i,(ht i).1,step i,(cv _ i.isLt.le).inter
    (convex_halfSpace_ge ((innerₗ (Space d) (u i)).isLinear) (t i)),
    fun z hz => ⟨kept i i le_rfl hz, (ht i).2.1 z hz⟩⟩

end CubePacking
end
