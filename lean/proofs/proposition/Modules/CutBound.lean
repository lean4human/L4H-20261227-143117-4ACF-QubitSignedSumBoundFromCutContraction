import Target

namespace Qubit
variable {g : ℕ}
theorem sq (x : Fin 3 → ℝ) : vlen x ^ 2 = vdot x x := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem maxBound (x : Fin g → Fin 3 → ℝ) (e : Fin g → Bool) :
    ∑ i, ∑ j, sgn (e i)*sgn (e j)*vdot (x i) (x j) ≤ biggest x ^ 2 := by
  have le : vlen (vsum x e) ≤ biggest x := Finset.le_sup' (fun s => vlen (vsum x s)) (Finset.mem_univ e)
  have p := pow_le_pow_left₀ (show 0 ≤ vlen (vsum x e) from Real.sqrt_nonneg _) le 2
  rw [sq] at p
  refine le_trans (le_of_eq ?_) p
  unfold vsum vdot
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun k i => ∑ j, sgn (e j)*x j k*(sgn (e i)*x i k))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intros
  ring

theorem weighted (x : Fin g → Fin 3 → ℝ) (C : Matrix (Fin g) (Fin g) ℝ) (h : cut C) :
    ∑ i, ∑ j, C i j * vdot (x i) (x j) ≤ biggest x ^ 2 := by
  obtain ⟨w,hw,tot,val⟩ := h
  calc
    _ = ∑ s, w s * (∑ i, ∑ j, sgn (s i)*sgn (s j)*vdot (x i) (x j)) := by
      simp only [val,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm (f:=fun s i => ∑ j, w s * (sgn (s i)*sgn (s j)*vdot (x i) (x j)))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    _ ≤ ∑ s, w s * biggest x ^ 2 := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (maxBound x s) (hw s)
    _ = _ := by rw [← Finset.sum_mul,tot,one_mul]
end Qubit

namespace Qubit
variable {g : ℕ}
theorem symmetry (u : Fin g → Fin 3 → ℝ) (a : Fin g → ℝ) (k l : Fin 3) :
    frame u a k l = frame u a l k := by
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rectangle {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simp_rw [show ∀ i, (∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ j, ∑ l, f i j k l from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [show ∀ i, (∑ j, ∑ l, f i j k l) = ∑ l, ∑ j, f i j k l from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]

theorem tensor (x u : Fin g → Fin 3 → ℝ)
    (hu : ∀ i, x i = vlen (x i) • u i) :
    let B := frame u (fun i => vlen (x i))
    ∑ i, ∑ j, corr u i j * vdot (x i) (x j) = (B*B).trace := by
  dsimp only
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,frame,corr,vdot,Finset.sum_mul_sum]
  rw [rectangle (fun i j k l => u i k*u j k*(x i l*x j l))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h (v : Fin g) : x v l = vlen (x v) * u v l := congrFun (hu v) l
  rw [h i,h j]
  ring
end Qubit

namespace Qubit
variable {g : ℕ}
theorem meanSq (f : Fin g → ℝ) :
    (∑ i, f i)^2 ≤ (g:ℝ) * ∑ i, (f i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin g => (1:ℝ)) f

theorem qbound (x : Fin g → Fin 3 → ℝ) :
    lengthSum x ^ 2 ≤ (g:ℝ) * quadSum x := by
  simpa only [sq,lengthSum,quadSum] using meanSq (fun i => vlen (x i))

theorem cutBound (x u : Fin g → Fin 3 → ℝ) (ρ : ℝ)
    (h : cut ((1-ρ) • (1 : Matrix (Fin g) (Fin g) ℝ) + ρ • corr u)) :
    (1-ρ)*quadSum x + ρ*(∑ i, ∑ j, corr u i j * vdot (x i) (x j)) ≤ biggest x ^ 2 := by
  classical
  have z := weighted x _ h
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    add_mul,Finset.sum_add_distrib,mul_assoc] at z
  simpa [quadSum,Finset.mul_sum] using z
end Qubit

namespace Qubit
variable {g : ℕ}
theorem bound3 (x u : Fin g → Fin 3 → ℝ)
    (hu : ∀ i, vdot (u i) (u i) = 1) :
    let B := frame u (fun i => vlen (x i))
    lengthSum x ^ 2 ≤ 3 * (B*B).trace := by
  intro B
  have tr : lengthSum x = ∑ i, B i i := by
    unfold B frame
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_assoc,← Finset.mul_sum]
    rw [show ∑ k, u i k*u i k=1 from hu i,mul_one]
  have le : ∑ i, B i i ^ 2 ≤ (B*B).trace := by
    apply Finset.sum_le_sum
    intro i _
    simp only [Matrix.diag_apply,Matrix.mul_apply,pow_two]
    apply Finset.single_le_sum (f:=fun k => B i k * B k i) _ (Finset.mem_univ i)
    intro j _
    rw [show B i j = B j i from symmetry _ _ _ _]
    exact mul_self_nonneg _
  rw [tr]
  have q := meanSq (fun i => B i i)
  norm_num at q
  linarith

theorem boundG (x u : Fin g → Fin 3 → ℝ)
    (hu : ∀ i, vdot (u i) (u i) = 1)
    (hx : ∀ i, x i = vlen (x i) • u i) :
    let B := frame u (fun i => vlen (x i))
    quadSum x ≤ (B*B).trace := by
  dsimp only
  rw [← tensor x u hx]
  apply Finset.sum_le_sum
  intro i _
  have eq : corr u i i = 1 := hu i
  conv_lhs => rw [← one_mul (vdot _ _),← eq]
  apply Finset.single_le_sum (f:=fun j => corr u i j * vdot (x i) (x j)) _ (Finset.mem_univ i)
  intro j _
  have e : vdot (x i) (x j) = vlen (x i)*vlen (x j)*corr u i j := by
    unfold vdot corr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show x i k=vlen (x i)*u i k from congrFun (hx i) k,
      show x j k=vlen (x j)*u j k from congrFun (hx j) k]
    ring
  rw [e,← mul_assoc,mul_comm (corr u i j),mul_assoc]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (mul_self_nonneg _)
end Qubit
