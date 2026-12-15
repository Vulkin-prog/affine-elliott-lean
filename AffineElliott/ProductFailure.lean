module

public import AffineElliott.TwoSlow

/-! # Uniform failure of the product law throughout every polylogarithmic range -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {N d : ℕ} {A : ℝ}

theorem pairFloor_eq (d : ℕ) : pairFloor d = exp (-192*(d:ℝ)) / 4 := by
  norm_num [pairFloor,survival,localCost,formSize,Fin.sum_univ_two,stepSlope,stepShift]
  ring

theorem step_interval (N : ℕ) : IntervalPoints N (2*N) (Ico N (N+N)) := by
  refine ⟨fun n hn => (natural_scale N).2 n hn,fun n hl hr => ?_⟩
  rw [two_mul,← Nat.cast_add] at hr
  exact mem_Ico.mpr ⟨(Nat.cast_lt.mp hl).le,Nat.cast_lt.mp hr⟩

theorem pairError_eq (hN : 0 < N) (t y : ℝ) :
    pairError N y t =
      joint stepSlope stepShift (fun l => (waveTest (opposite t l)).value y)
        (fun _ => 1) (Ico N (N+N)) / (N:ℂ) -
        ((2*(N:ℝ)-N:ℝ):ℂ)/(N:ℂ) * cycle 1 (fun _ => 1) *
        (∏ l, (waveTest (opposite t l)).mean N y) := by
  have he (l : Fin 2) : (waveTest (opposite t l)).value y = roughWave y (opposite t l) := rfl
  have hu : ((2*(N:ℝ)-N:ℝ):ℂ)/(N:ℂ) = 1 := by
    rw [two_mul,add_sub_cancel_right,Complex.ofReal_natCast,div_self (by exact_mod_cast hN.ne')]
  simp only [pairError,neighbor_joint,he,hu,Fin.prod_univ_two]
  simp [cycle,opposite]

/-- The precise discrepancy in (rough) for the fixed forms n and n+1,
period one, constant weight and the half-open full dyadic interval. -/
theorem product_failure (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∃ B : Fin 2 → Observation,
      ∀ y : ℝ, 1 ≤ y → y ≤ (log N)^A →
      exp (-192*(⌈A⌉₊:ℝ)) / 4 ≤
      ‖joint stepSlope stepShift (fun l => (B l).value y) (fun _ => 1) (Ico N (N+N)) / (N:ℂ) -
        ((2*(N:ℝ)-N:ℝ):ℂ)/(N:ℂ) * cycle 1 (fun _ => 1) *
        (∏ l, (B l).mean N y)‖ := by
  have hd := Nat.ceil_pos.mpr hA
  filter_upwards [simultaneous_failure hd one_pos one_pos,
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N h hl hn
  obtain ⟨t,_,_,_,he⟩ := h
  refine ⟨fun j => waveTest (opposite t j),fun y hy hu => ?_⟩
  have h' := hu.trans ((rpow_le_rpow_of_exponent_le hl (Nat.le_ceil A)).trans_eq
    (rpow_natCast _ _))
  rw [← pairError_eq hn,← pairFloor_eq]
  exact (he y (zero_le_one.trans hy) h').2.2.2

end
end AffineElliott
end
