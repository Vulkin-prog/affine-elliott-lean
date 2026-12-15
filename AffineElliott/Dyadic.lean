module

public import AffineElliott.Factors

/-! # Extracting a large dyadic correlation without a logarithmic loss -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem prefix_norm {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (N : ℕ) :
    ‖partialSum g N‖ ≤ (N:ℝ) := by
  simpa [partialSum] using (norm_sum_le_of_le (Icc 1 N) (f:=g) (n:=fun _ => 1) (fun j _ => hg j))

theorem prefix_split (g : ℕ → ℂ) {m n : ℕ} (h : m≤n) :
    partialSum g n = partialSum g m + ∑ j ∈ Ioc m n, g j := by
  have he (r : ℕ) : Icc 1 r = Ioc 0 r := by ext x; simp; omega
  rw [partialSum,partialSum,he,he,sum_Ioc_consecutive g (Nat.zero_le _) h]

theorem half_scale (m : ℕ) : InScale ((m:ℝ)/2) (Ioc (m/2) m) := by
  refine ⟨by rw [coe_Ioc]; exact Set.ordConnected_Ioc,?_⟩
  intro n hn
  obtain ⟨hu,hv⟩ := mem_Ioc.mp hn
  have hL : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
  have hR : (n:ℝ) ≤ m := by exact_mod_cast hv
  constructor <;> linarith

/-- A prefix with nontrivial mean has a large terminal half of some
prefix of comparable size. The normalization is the real scale m/2. -/
theorem extract_scale {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    {N : ℕ} {η : ℝ} (hη : 0<η) (h : η*N < ‖partialSum g N‖) :
    ∃ Y : ℝ, η/4*N < Y ∧ Y ≤ N ∧
      ∃ I : Finset ℕ, InScale Y I ∧ η/2 * Y < ‖∑ n ∈ I, g n‖ := by
  let P := fun m : ℕ => η/2 * N + η/2 * m < ‖partialSum g m‖
  have ex : ∃ m, P m := ⟨N,by unfold P; linarith⟩
  let m := Nat.find ex
  have hN : m ≤ N := Nat.find_min' ex (by unfold P; linarith)
  have hu : η/2 * N + η/2 * m < ‖partialSum g m‖ := Nat.find_spec ex
  have hb := hu.trans_le (prefix_norm hg m)
  have hm : m ≠ 0 := by
    intro h0
    rw [h0,Nat.cast_zero,mul_zero,add_zero] at hb
    exact not_lt_of_ge (by positivity) hb
  have hi : ¬P (m/2) := Nat.find_min ex (show m/2 < m by omega)
  have he : ‖partialSum g (m/2)‖ ≤ η/2 * N + η/2 * ((m/2:ℕ):ℝ) := le_of_not_gt hi
  have hw : ((m/2:ℕ):ℝ) ≤ (m:ℝ)/2 := (le_div_iff₀ (by norm_num)).mpr (by
    exact_mod_cast (show (m/2)*2 ≤ m by omega))
  refine ⟨(m:ℝ)/2,?_,?_,_,half_scale m,?_⟩
  · linarith [show 0≤η/2*m by positivity]
  · linarith [Nat.cast_le (α:=ℝ) |>.mpr hN,Nat.cast_nonneg (α:=ℝ) m]
  rw [prefix_split g (show m/2≤m by omega)] at hu
  have hz := hu.trans_le (norm_add_le _ _)
  linarith [mul_le_mul_of_nonneg_left hw hη.le]

theorem scale_floor {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ Y : ℝ, η/4*N < Y → 1<Y ∧ (N:ℝ) ≤ Y^2 := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show 0<η/4 by positivity)
  filter_upwards [h.eventually (eventually_gt_atTop (max 1 (4/η)))] with N hn Y hy
  obtain ⟨ha,hb⟩ := max_lt_iff.mp (lt_trans hn hy)
  have ht := (div_lt_iff₀ hη).mp hb
  refine ⟨ha,?_⟩
  have hq := mul_lt_mul_of_pos_right hy (show 0<Y by linarith)
  nlinarith [mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) N)]

end
end AffineElliott
end
