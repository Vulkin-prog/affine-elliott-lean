module

public import AffineElliott.RankinMean
public import AffineElliott.L1Joint

/-! # Simultaneous divisor cuts using one maximal moment -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k D : ℕ} {z r : ℝ} {q : Fin k → ℕ}
  {χ : (i : Fin k) → DirichletCharacter ℂ (q i)} {f : Fin k → ℕ → ℂ}

theorem rankin_product {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) (hr : 0 ≤ r)
    {j : Fin k} (hj : D < m j) :
    ((∏ i, divisorCount (m i)^2) * (D:ℝ)^r) ≤
      ∑ i, smoothMoment k (r*k) (m i) := by
  let t := fun i => divisorCount (m i)^2 * (m i:ℝ)^r
  obtain ⟨l,_,hl⟩ := exists_max_image univ t ⟨j,mem_univ j⟩
  have hp (i) : 1 ≤ (m i:ℝ)^r := one_le_rpow (by exact_mod_cast hm i) hr
  have hD : (D:ℝ)^r ≤ ∏ i, (m i:ℝ)^r := by
    apply (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hj.le) hr).trans
    rw [← prod_erase_mul _ _ (mem_univ j)]
    exact le_mul_of_one_le_left (zero_le_one.trans (hp j)) (one_le_prod₀ (fun i _ => hp i))
  calc
    _ ≤ (∏ i, divisorCount (m i)^2) * ∏ i, (m i:ℝ)^r :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ∏ i, t i := (prod_mul_distrib).symm
    _ ≤ ∏ _i : Fin k, t l :=
      prod_le_prod₀ (fun _ _ => by unfold t; positivity) hl
    _ = smoothMoment k (r*k) (m l) := by
      rw [prod_const,card_univ,Fintype.card_fin,smoothMoment,rpow_mul_natCast
        (Nat.cast_nonneg _),pow_mul,← mul_pow]
    _ ≤ _ := single_le_sum (fun i _ => moment_nonneg k (r*k) (m i)) (mem_univ l)

theorem cut_product {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (hr : 0 ≤ r)
    (hf : ∀ i, MatchesAbove (χ i) (f i) z) (D : ℕ) :
    ‖(∏ i, positivePart (f i) (n i)) - ∏ i, charCut (χ i) D (f i) (n i)‖ * (D:ℝ)^r ≤
      2 * ∑ i, smoothMoment k (r*k) (smooth z (n i)) := by
  have h (i : Fin k) : positivePart (f i) (n i) = f i (n i) :=
    ite_eq_right (hn i).ne'
  by_cases hs : ∀ i, smooth z (n i) ≤ D
  · simp_rw [h,fun i => charCut_exact (hf i) (hn i) (hs i),sub_self,norm_zero,zero_mul]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => moment_nonneg _ _ _)
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  let m := fun i => smooth z (n i)
  have hm (i) : 0 < m i := (parts_pos z (hn i)).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (rankin_product hm hr hj)
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [← mul_assoc,two_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · exact (prod_unit_bound (fun i _ => by rw [h]; exact (hf i).1.2.1 _ (hn i))).trans
      (one_le_prod₀ fun i _ => one_le_pow₀ (divisorCount_ge (hm i)))
  · rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => charCut_norm (hf i) (hn i) D)

def cutCost (a : Fin k → ℕ) (b : Fin k → ℤ) (z r : ℝ) (D : ℕ) :=
  2*k*(formSize a b:ℝ)*exp (rankinConstant k * ∑ p ∈ primes z, 1/(p:ℝ)) / (D:ℝ)^r

theorem cutCost_nonneg (a : Fin k → ℕ) (b : Fin k → ℤ) (z r : ℝ) (D : ℕ) :
    0 ≤ cutCost a b z r D := by unfold cutCost; positivity

theorem cut_joint {a : Fin k → ℕ} {b : Fin k → ℤ} {v : ℕ → ℂ} {X : ℝ} {I : Finset ℕ}
    (ha : Forms a b) (hX : (formSize a b:ℝ) ≤ X) (hi : InScale X I)
    (hv : ∀ n, ‖v n‖ ≤ 1) (hf : ∀ i, MatchesAbove (χ i) (f i) z)
    (hr : 0 ≤ r) (ht : r*k * log z ≤ 1/4) (hz : 0 ≤ z) (hD : 0 < D) :
    ‖joint a b (fun i => positivePart (f i)) v I -
      joint a b (fun i => charCut (χ i) D (f i)) v I‖ ≤ cutCost a b z r D * X := by
  let N := ⌊formSize a b * X⌋₊
  let u := fun n => smoothMoment k (r*k) (smooth z n)
  let E := exp (rankinConstant k * ∑ p ∈ primes z, 1/(p:ℝ))
  have hx := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hX
  have hn := lin_in_scale ha hX hi
  rw [joint,joint,← sum_sub_distrib,cutCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ n ∈ I, 2 * ∑ i, u (lin (a i) (b i) n) := by
      refine sum_le_sum fun n h => ?_
      rw [← mul_sub,norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hv n))
        (by positivity)).trans (cut_product (fun i => (mem_Ioc.mp (hn n h i)).1) hr hf D)
    _ ≤ 2 * ∑ _i : Fin k, (N:ℝ)*E := by
      rw [← mul_sum,sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
      exact (lin_sum_le (u:=u) (ha.2.1 i) (fun n h => hn n h i)
        (fun _ _ => moment_nonneg _ _ _)).trans (rankin_mean k (by positivity) ht hz N)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have he := Nat.floor_le (show 0 ≤ formSize a b * X by positivity)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he (show 0 ≤ E from (exp_pos _).le))
          (Nat.cast_nonneg k)) (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by unfold E; ring)

end
end AffineElliott
end
