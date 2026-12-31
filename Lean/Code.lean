module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

open Finset
namespace CubePacking
variable {d : ℕ}
public abbrev Word (d : ℕ) := Fin d → Bool

@[expose] public def agree (c b : Word d) : ℕ := ∑ i, if c i = b i then 1 else 0

public lemma agree_symm (c b : Word d) : agree c b = agree b c := by
  simp only [agree, eq_comm]

@[expose] public def Sparse (C : Finset (Word d)) : Prop :=
  ∀ c ∈ C, ∀ b ∈ C, c ≠ b → 4 * agree c b ≤ 3 * d

public lemma maximalCode (hd : 0 < d) :
    ∃ C : Finset (Word d), Sparse C ∧ ∀ b, ∃ c ∈ C, 3 * d < 4 * agree c b := by
  classical
  let S := (univ : Finset (Finset (Word d))).filter Sparse
  have ne : S.Nonempty := ⟨∅, by simp [S, Sparse]⟩
  obtain ⟨C, hC, hm⟩ := exists_max_image S card ne
  have hs : Sparse C := (mem_filter.mp hC).2
  refine ⟨C, hs, fun b => ?_⟩
  by_cases hb : b ∈ C
  · exact ⟨b, hb, by simp [agree]; omega⟩
  by_contra! h
  have mem : insert b C ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hxC <;> rcases mem_insert.mp hy with rfl | hy
    · exact (hxy rfl).elim
    · rw [agree_symm]; exact h y hy
    · exact h x hxC
    · exact hs x hxC y hy hxy
  have := hm _ mem
  rw [card_insert_of_notMem hb] at this
  omega

public lemma weight_sum (c : Word d) : ∑ b : Word d, (3 : ℝ) ^ agree c b = 4 ^ d := by
  let f (i : Fin d) (x : Bool) : ℝ := 3 ^ (if c i = x then 1 else 0 : ℕ)
  have one (i : Fin d) : ∑ x, f i x = 4 := by
    rw [Fintype.sum_bool]; unfold f; cases c i <;> norm_num
  have h := Fintype.prod_sum (κ := fun _ : Fin d => Bool) f
  simp only [one, prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  apply sum_congr rfl
  intro b _
  simp only [agree, f, Finset.prod_pow_eq_pow_sum]

public theorem code (hd : 0 < d) :
    ∃ C : Finset (Word d), Sparse C ∧ (27 : ℝ)^d < (C.card : ℝ)^4 * 16^d := by
  obtain ⟨C, hs, hc⟩ := maximalCode hd
  let m := 3*d / 4 + 1
  have bound (b : Word d) : (3 : ℝ)^m ≤ ∑ c ∈ C, (3 : ℝ)^agree c b := by
    obtain ⟨c, hmem, hlt⟩ := hc b
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show m ≤ agree c b by
      unfold m; omega)).trans (single_le_sum (f := fun c => (3 : ℝ)^agree c b)
        (fun _ _ => by positivity) hmem)
  have ht := sum_le_sum (s := univ) (fun b _ => bound b)
  rw [sum_comm] at ht
  simp only [weight_sum, sum_const, card_univ, Word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at ht
  have h2 : (3 : ℝ)^m ≤ C.card * (2 : ℝ)^d := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2^d)
    calc
      _ ≤ _ := ht
      _ = _ := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  refine ⟨C, hs, ?_⟩
  calc
    (27 : ℝ)^d = 3^(3*d) := by rw [pow_mul]; norm_num
    _ < (3^m : ℝ)^4 := by
      rw [← pow_mul]; exact pow_lt_pow_right₀ (by norm_num) (by unfold m; omega)
    _ ≤ ((C.card : ℝ) * 2^d)^4 := pow_le_pow_left₀ (by positivity) h2 4
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm d 4, pow_mul]; norm_num
end CubePacking
