import Target
import CutBound

theorem wishpool_solution : wishpool_target_prop := by
  intro g ρ hg hρ hρ' h x u hu B
  have H := fun i => (hu i).1
  have X := fun i => (hu i).2
  have first := Qubit.cutBound x u ρ (h u H)
  rw [Qubit.tensor x u X] at first
  refine ⟨first,?_⟩
  have q := Qubit.qbound x
  have b : lengthSum x ^ 2 ≤ ((min 3 g:ℕ):ℝ) * (B*B).trace := by
    rcases le_total 3 g with h3|h3
    · rw [min_eq_left h3]
      norm_num
      exact Qubit.bound3 x u H
    · rw [min_eq_right h3]
      exact q.trans (mul_le_mul_of_nonneg_left (Qubit.boundG x u H X) (by positivity))
  have gp : 0 < (g:ℝ) := by positivity
  have mp : 0 < ((min 3 g:ℕ):ℝ) := by positivity
  have A := (div_le_iff₀ gp).mpr (q.trans_eq (mul_comm _ _))
  have C := (div_le_iff₀ mp).mpr (b.trans_eq (mul_comm _ _))
  refine le_trans ?_ first
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left A (by linarith))
    (mul_le_mul_of_nonneg_left C hρ)
