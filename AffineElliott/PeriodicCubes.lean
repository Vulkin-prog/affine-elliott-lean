module

public import AffineElliott.CubeLimit

/-! # Separation of the periodic and real cube variables -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3 MeasureTheory
open scoped BigOperators

theorem disk_mul_zero {R : Type*} [NormedDivisionRing R] {f g : ℕ → R}
    (hf : ∀ᶠ i in atTop, ‖f i‖ ≤ 1) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun i => f i * g i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (tendsto_zero_iff_norm_tendsto_zero.mp hg)
  filter_upwards [hf] with i hi
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hi

variable {q s : ℕ} [NeZero q]

theorem periodicTensor_avg (U : ZMod q → ℂ) (s : ℕ) :
    (𝔼 r : CubeCoord s → ZMod q, periodicTensor U r) = gowersMoment s U := by
  rw [← mixedGowersMoment_const,mixedGowersMoment_eq_expect_cube,← expect_product',univ_product_univ]
  let e : (CubeCoord s → ZMod q) ≃ (Fin s → ZMod q) × ZMod q :=
    (Equiv.piOptionEquivProd (β:=fun _ : Option (Fin s) => ZMod q)).trans (Equiv.prodComm _ _)
  exact Fintype.expect_equiv e _ _ fun _ => rfl

theorem periodicTensor_shift (U : ZMod q → ℂ) (a : ZMod q) (s : ℕ) :
    gowersMoment s (fun n => U (a+n)) = gowersMoment s U := by
  rw [← mixedGowersMoment_const,← mixedGowersMoment_const s U,
    mixedGowersMoment_eq_expect_cube,mixedGowersMoment_eq_expect_cube]
  apply Finset.expect_congr rfl
  intro h _
  apply Fintype.expect_equiv (Equiv.addLeft a)
  intro x
  simp only [mixedCubeProduct,Equiv.coe_addLeft,add_assoc]

def scaledCubeSum (s m : ℕ) (g : ℤ → ℂ) :=
  supportedCubeSum s (↑(Ico (0:ℤ) m)) (fun _ => g) / (m:ℂ)^(s+1)

theorem residue_difference {m : ℕ} (hm : 0 < m) (U : ZMod q → ℂ) (F : ℝ → ℂ) (s : ℕ) :
    scaledCubeSum s m (residueBlock U F m) - gowersMoment s U * realCubeIntegral s F =
    (∑ r : CubeCoord s → ZMod q, periodicTensor U r *
      ((∫ x, sampledTensor m r F x) - realCubeIntegral s F)) / (q:ℂ)^(s+1) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  rw [periodic_quadrature hm,← periodicTensor_avg,Fintype.expect_eq_sum_div_card]
  have he : (Fintype.card (CubeCoord s → ZMod q):ℂ) = (q:ℂ)^(s+1) := by
    simp [ZMod.card,CubeCoord]
  rw [he,scaledCubeSum,div_pow]
  have hq := NeZero.pos q
  rw [sub_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_right_comm _ ((m:ℂ)^(s+1)),
      mul_comm ((q:ℂ)^(s+1)),mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne') : (q:ℂ)^(s+1) ≠ 0)]

variable {F : ℕ → ℝ → ℂ} {m : ℕ → ℕ}

theorem periodic_cube_limit (hf : RegularUnit F) (hm : Tendsto m atTop atTop)
    {U : ℕ → ZMod q → ℂ} (hU : ∀ᶠ i in atTop, ∀ n, ‖U i n‖ ≤ 1) (s : ℕ) :
    Tendsto (fun i => scaledCubeSum s (m i) (residueBlock (U i) (F i) (m i)) -
      gowersMoment s (U i) * realCubeIntegral s (F i)) atTop (𝓝 0) := by
  have h (r : CubeCoord s → ZMod q) := disk_mul_zero
    (f:=fun i => periodicTensor (U i) r)
    (hU.mono fun i hi => tensor_disk (fun _ => hi _)) (residue_cube_limit hf hm r)
  have h' := (tendsto_finsetSum univ (fun r _ => h r)).div_const ((q:ℂ)^(s+1))
  rw [sum_const_zero,zero_div] at h'
  apply h'.congr'
  filter_upwards [hm.eventually_gt_atTop 0] with i hi
  exact (residue_difference hi _ _ _).symm

def cubeDensity (s m : ℕ) := (Nat.card (BlockCube s m) : ℝ) / (m:ℝ)^(s+1)

theorem cubeDensity_top (s : ℕ) : Tendsto (cubeDensity s) atTop (𝓝 (unitVolume s)) := by
  have h := periodic_cube_limit regular_one tendsto_id (q:=1) (U:=fun _ _ => 1)
    (Eventually.of_forall fun i n => norm_one.le) s
  have he (n : ℕ) : residueBlock (q:=1) (fun _ => 1) (fun _ => 1) n = fun _ => 1 :=
    funext fun _ => one_mul _
  simp only [id_eq,scaledCubeSum,he,one_mul,supportedCubeSum_one,
    gowersMoment_const_one] at h
  have h' := tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp h)
  have h'' := (Complex.continuous_re.tendsto _).comp h'
  unfold cubeDensity BlockCube
  simpa only [Function.comp_def,unitVolume,Complex.ofReal_re,← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,← Complex.ofReal_div] using h''

end
end AffineElliott
end
