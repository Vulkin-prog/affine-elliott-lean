module

public import AffineElliott.SparseCells

/-! # A quantitative Vandermonde estimate for separated evaluation points -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {x : Fin k → ℝ} {T E : ℝ}

theorem det_disk (M : Matrix (Fin k) (Fin k) ℝ) (hm : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ k.factorial := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp [Fintype.card_perm])
  intro σ _
  have hs : |(((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  rw [abs_mul,hs,one_mul,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hm _ _)

theorem adjugate_disk (M : Matrix (Fin k) (Fin k) ℝ) (hm : ∀ i j, |M i j| ≤ 1)
    (i j : Fin k) : |M.adjugate i j| ≤ k.factorial := by
  rw [Matrix.adjugate_apply]
  refine det_disk _ fun u v => ?_
  rw [Matrix.updateRow_apply,Pi.single_apply]
  split_ifs <;> first | exact hm _ _ | norm_num

theorem vandermonde_min (ht : 1 ≤ T) (hs : SeparatedPoints x (1/T)) :
    1 / T^(k*k) ≤ |(Matrix.vandermonde x).det| := by
  have ht' := zero_lt_one.trans_le ht
  rw [Matrix.det_vandermonde,abs_prod]
  have hm (i : Fin k) : (1/T)^k ≤ |∏ j ∈ Ioi i, (x j - x i)| := by
    rw [abs_prod]
    have hc : (Ioi i).card ≤ k := by rw [Fin.card_Ioi]; omega
    apply (pow_le_pow_of_le_one (by positivity)
      ((div_le_iff₀ ht').mpr (by simpa)) hc).trans
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun j hj => hs j i (mem_Ioi.mp hj).ne')
  simpa [← pow_mul,div_pow] using
    prod_le_prod₀ (s:=univ) (fun _ _ => by positivity) (fun i _ => hm i)

/-- The constants are deliberately loose. Only a power of the minimum
spacing is used in excluding simultaneous small values. -/
theorem interpolate_bound (ht : 1 ≤ T) (hx : ∀ i, |x i| ≤ 1)
    (hs : SeparatedPoints x (1/T)) {u : Fin k → ℝ} (_he : 0 ≤ E)
    (hu : ∀ i, |∑ l, x i ^ (l : Fin k).val * u l| ≤ E) (l : Fin k) :
    |u l| ≤ k * k.factorial * E * T^(k*k) := by
  let M := Matrix.vandermonde x
  have hb : ∀ i j, |M i j| ≤ 1 := by
    intro i j
    rw [show M i j = x i ^ j.val from Matrix.vandermonde_apply _ _ _,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hx _)
  have hm (i) : |M.mulVec u i| ≤ E := by
    simpa [M,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply] using hu i
  have h : M.adjugate.mulVec (M.mulVec u) = M.det • u := by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hd : |M.det| * |u l| ≤ k * k.factorial * E := by
    rw [← abs_mul,show M.det * u l = _ from (congrFun h l).symm]
    rw [Matrix.mulVec_apply,dotProduct]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_card_nsmul _ _ (k.factorial * E) ?_).trans_eq
      (by simp [nsmul_eq_mul,mul_assoc])
    intro i _
    rw [abs_mul]
    exact mul_le_mul (adjugate_disk M hb l i) (hm i) (abs_nonneg _) (by positivity)
  have hu' := (mul_le_mul_of_nonneg_right (vandermonde_min ht hs) (abs_nonneg (u l))).trans hd
  have ht' := zero_lt_one.trans_le ht
  rwa [one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity)] at hu'

theorem inverse_points (ht : 1 ≤ T) {X : ℝ} (hx : 0 < X)
    (hb : ∀ i, X ≤ x i ∧ x i ≤ 3*X) (hs : SeparatedPoints x (X/T)) :
    (∀ i, |X/x i| ≤ 1) ∧ SeparatedPoints (fun i => X/x i) (1/(9*T)) := by
  have ht' := zero_lt_one.trans_le ht
  have hp (i) := hx.trans_le (hb i).1
  constructor
  · intro i
    rw [abs_of_pos (div_pos hx (hp i)),div_le_one (hp i)]
    exact (hb i).1
  intro i j hij
  have he : X/x i - X/x j = X*(x j-x i)/(x i*x j) := by
    have := hp i
    have := hp j
    field_simp
  rw [he,abs_div,abs_mul,abs_of_pos hx,abs_of_pos (mul_pos (hp i) (hp j))]
  calc
    _ = X*(X/T)/(3*X*(3*X)) := by field_simp; norm_num
    _ ≤ _ := by
      have := hp i
      have := hp j
      gcongr
      · exact hs j i hij.symm
      · exact (hb i).2
      · exact (hb j).2

end
end AffineElliott
end
