module

public import AffineElliott.PowerDifference

/-! # A common denominator for shifted monomial coefficients -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace PowerPhase
open AddCircle
variable {s N : ℕ} {V : ℝ}

def bound (s : ℕ) := ∑ j : Fin (s+1), ∑ i : Fin (s+1), (entry j.val i.val).natAbs

def loss (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => s.factorial * (s.factorial ^ k + bound s * loss s k)

theorem row_bound (j : Fin (s+1)) : (∑ i ∈ univ.filter (j < ·),
    ((entry j.val i.val).natAbs:ℝ)) ≤ bound s := by
  unfold bound
  push_cast
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (single_le_sum (f:=fun j : Fin (s+1) => ∑ i : Fin (s+1), ((entry j.val i.val).natAbs:ℝ))
      (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ j))

theorem tail_bound {x : Fin (s+1) → CircleOne} (hN : 1 ≤ N) (j : Fin (s+1))
    (hx : ∀ i, j < i → (N:ℝ)^i.val * ‖x i‖ ≤ V) (hV : 0 ≤ V) :
    (N:ℝ)^j.val * ‖∑ i ∈ univ.filter (j < ·), entry j.val i.val • x i‖ ≤ (bound s:ℝ) * V := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (N:ℝ)^j.val)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (row_bound j) hV)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have hij := (mem_filter.mp hi).2
  have he : ‖entry j.val i.val • x i‖ ≤ (entry j.val i.val).natAbs * ‖x i‖ := by
    simpa [Int.norm_eq_abs,Int.cast_abs] using norm_zsmul_le (n:=entry j.val i.val) (a:=x i)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (N:ℝ)^j.val)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (hx i hij)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hN)
    (show j.val ≤ i.val from hij.le)) (norm_nonneg _)

theorem first_bound {x : Fin (s+1) → CircleOne} (hV : 1 ≤ V)
    (h : smoothnessNorm s N (phase x) ≤ V) (j : Fin (s+1)) (a : ℕ) :
    (N:ℝ)^j.val * ‖a • iterFwdDiff j.val (phase x) 0‖ ≤ (a:ℝ) * V := by
  apply (mul_le_mul_of_nonneg_left norm_nsmul_le (by positivity : 0 ≤ (N:ℝ)^j.val)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hj : j.val = 0
  · rw [hj,pow_zero,one_mul]
    exact (AddCircle.norm_le_half_period (p:=1) one_ne_zero).trans (by rw [abs_one];linarith)
  exact (smoothnessNorm_le_iff (zero_le_one.trans hV)).mp h _ (mem_Icc.mpr ⟨by omega,by omega⟩)

theorem back_substitution {x : Fin (s+1) → CircleOne} (hN : 1 ≤ N) (hV : 1 ≤ V)
    (h : smoothnessNorm s N (phase x) ≤ V) (k : ℕ) (j : Fin (s+1)) (hj : s - j.val < k) :
    (N:ℝ)^j.val * ‖s.factorial^k • x j‖ ≤ (loss s k:ℝ) * V := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    obtain ⟨b,hb⟩ := Nat.factorial_dvd_factorial (show j.val ≤ s by omega)
    have hb' : (b:ℝ) ≤ s.factorial := by
      exact_mod_cast (show b ≤ s.factorial by rw [hb];exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
    let a := s.factorial^k
    have he : s.factorial^(k+1) • x j =
        b • (a • iterFwdDiff j.val (phase x) 0 -
          ∑ i ∈ univ.filter (j < ·), entry j.val i.val • (a • x i)) := by
      rw [pow_succ,show s.factorial^k * s.factorial = b * (a*j.val.factorial) by
        change a * s.factorial = _;rw [hb];ring,mul_smul,mul_smul,diagonal,smul_sub,smul_sum]
      simp only [smul_comm a (entry _ _)]
    rw [he]
    apply (mul_le_mul_of_nonneg_left norm_nsmul_le (by positivity : 0 ≤ (N:ℝ)^j.val)).trans
    rw [mul_left_comm,loss,Nat.cast_mul,mul_assoc]
    apply mul_le_mul hb' _ (by positivity) (by positivity)
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ (N:ℝ)^j.val)).trans
    rw [mul_add,Nat.cast_add,add_mul,Nat.cast_mul,mul_assoc]
    refine add_le_add (first_bound hV h j a) ?_
    exact tail_bound (x:=fun i => a • x i) hN j
      (fun i hi => ih i (by omega)) (by positivity)

end PowerPhase

end
end AffineElliott
end
