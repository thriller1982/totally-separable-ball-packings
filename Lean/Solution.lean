module

public import Geometry

open MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace CubePacking

public lemma ratio (d N : ℕ) (h : (27:ℝ)^d < (N:ℝ)^4 * 16^d) :
    (256/243 : ℝ)^((d:ℝ)/4) < 2^d * (N:ℝ) / (9/4)^d := by
  apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
  have e : ((256/243 : ℝ)^((d:ℝ)/4))^4 = (256/243 : ℝ)^d := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 256/243),
      show (d:ℝ)/4 * (↑(4:ℕ):ℝ) = d by push_cast; ring, Real.rpow_natCast]
  rw [e]
  have h' := (div_lt_iff₀ (by positivity : (0:ℝ) < 16^d)).mpr h
  calc
    (256/243 : ℝ)^d = (27^d / 16^d) * ((8/9)^d)^4 := by
      rw [← div_pow, ← pow_mul, Nat.mul_comm d 4, pow_mul, ← mul_pow]
      norm_num
    _ < (N:ℝ)^4 * ((8/9)^d)^4 := mul_lt_mul_of_pos_right h' (by positivity)
    _ = _ := by
      rw [← mul_pow, show (8/9:ℝ) = 2 / (9/4) by norm_num, div_pow]
      ring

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
  have hd0 : 0 < d := by omega
  obtain ⟨C, hs, h⟩ := code hd0
  have hn : 1 < C.card := by
    by_contra! hsmall
    have h1 : (C.card : ℝ) ≤ 1 := by exact_mod_cast hsmall
    have le : (C.card : ℝ)^4 ≤ 1 := pow_le_one₀ (by positivity) h1
    exact (not_lt_of_ge ((mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 16^d) le).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (16:ℝ) ≤ 27) d))) h
  let w : Fin C.card → Word d := fun i => (C.equivFin.symm i).val
  have hw (i j : Fin C.card) (hij : i ≠ j) : 4 * agree (w i) (w j) ≤ 3 * d :=
    hs _ (C.equivFin.symm i).property _ (C.equivFin.symm j).property
      (fun he => hij (C.equivFin.symm.injective (Subtype.ext he)))
  let x := fun i => center (w i)
  have inc (i) : closedBall (x i) 1 ⊆ cube d := inside _
  have sep (i) : ∃ u t, Isolates x i u t := ⟨_, _, isolates_center hd w hw i⟩
  refine ⟨C.card, hn, x, inc, fun i j hij => apart hd (hw i j hij), sep,
    cut_sequence x inc sep, measure_cube d, ?_, ?_⟩
  · rw [measure_cube, ENNReal.toReal_ofReal (by positivity)]
    have hr := (Real.one_lt_rpow (by norm_num : (1:ℝ) < 256/243)
      (by positivity : (0:ℝ) < (d:ℝ)/4)).trans (ratio d C.card h)
    simpa using (lt_div_iff₀ (by positivity : (0:ℝ) < (9/4)^d)).mp hr
  · rw [measure_cube, ENNReal.toReal_ofReal (by positivity)]
    exact ratio d C.card h

end CubePacking
end
