module

public import AffineElliott.PolynomialTests

/-! # One-dimensional quadrature as the order-zero cube identity -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory OAI.Erdos3

variable {q m u : ℕ} {U : ℕ → ℂ}

def unitIntegral (F : ℝ → ℂ) := ∫ x in Set.Ico (0:ℝ) 1, F x

theorem integral_zero_cube (F : ℝ → ℂ) : realCubeIntegral 0 F = unitIntegral F := by
  have h := (volume_preserving_piUnique (fun _ : CubeCoord 0 => ℝ)).integral_comp' (unitPad F)
  rw [unitIntegral,← integral_indicator measurableSet_Ico]
  change realCubeIntegral 0 F = ∫ x, unitPad F x
  rw [← h,realCubeIntegral]
  congr 1
  ext x
  simp [realTensor,cubeTensor,booleanWeight,corner,cubeShift,conjugationPower]
  rfl

def pointCube (i : Fin m) : BlockCube 0 m :=
  ⟨(fun _ => 0,i.val),by
    intro ω
    simp [cubeShift]⟩

def pointCubeEquiv (m : ℕ) : Fin m ≃ BlockCube 0 m where
  toFun := pointCube
  invFun c := ⟨c.val.2.toNat,by
    have h := cubeCoords_mem c default
    simp [corner,cubeShift,cubeCoords] at h
    omega⟩
  left_inv i := by simp [pointCube]
  right_inv c := by
    apply Subtype.ext
    refine Prod.ext (Subsingleton.elim _ _) ?_
    have h := cubeCoords_mem c default
    simp [corner,cubeShift,cubeCoords] at h
    exact Int.toNat_of_nonneg h.1

theorem sum_zero_cube (g : ℤ → ℂ) (m : ℕ) :
    scaledCubeSum 0 m g = cycle m (fun j => g (j:ℤ)) := by
  rw [scaledCubeSum,cycle,zero_add,pow_one,← Fin.sum_univ_eq_sum_range]
  congr 1
  symm
  apply Fintype.sum_equiv (pointCubeEquiv m)
  intro i
  simp [mixedCubeProduct,pointCubeEquiv,pointCube,booleanWeight,cubeShift,
    conjugationPower]

theorem mean_zero_cube [NeZero q] (U : ℕ → ℂ) :
    gowersMoment 0 (fun x : ZMod q => U x.val) = cycle q U := by
  rw [gowersMoment,Fintype.expect_eq_sum_div_card,ZMod.card,cycle,sum_zmod]

def gridAvg (U : ℕ → ℂ) (u m : ℕ) (F : ℝ → ℂ) :=
  cycle m (fun j => U (u+j) * F (j/(m:ℝ)))

theorem grid_zero_cube [NeZero q] (hU : Weight q U) (F : ℝ → ℂ) (u m : ℕ) :
    scaledCubeSum 0 m (residueBlock (shiftedResidue q u U) F m) =
      gridAvg U u m F := by
  rw [sum_zero_cube,gridAvg]
  congr 1
  funext j
  rw [residueBlock,shifted_nat hU _ (Int.natCast_nonneg j),Int.toNat_natCast]

variable {m u : ℕ → ℕ} {U : ℕ → ℕ → ℂ} {F : ℕ → ℝ → ℂ}

theorem grid_average (hq : 0 < q) (hU : ∀ᶠ i in atTop, Weight q (U i))
    (hm : Tendsto m atTop atTop) (hf : RegularUnit F) (u : ℕ → ℕ) :
    Tendsto (fun i => gridAvg (U i) (u i) (m i) (F i) -
      cycle q (U i) * unitIntegral (F i)) atTop (𝓝 0) := by
  let : NeZero q := ⟨hq.ne'⟩
  have h := periodic_cube_limit hf hm (U:=fun i => shiftedResidue q (u i) (U i))
    (hU.mono fun _ hi _ => hi.2 _) 0
  apply h.congr'
  filter_upwards [hU] with i hi
  rw [grid_zero_cube hi,shifted_moment,mean_zero_cube,integral_zero_cube]

theorem grid_fixed (hq : 0 < q) {U : ℕ → ℂ} {F : ℝ → ℂ} (hU : Weight q U)
    (hf : UnitAmplitude F) (hc : ContinuousOn F (Set.Icc 0 1)) (u : ℕ → ℕ) :
    Tendsto (fun m => gridAvg U (u m) m F) atTop (𝓝 (cycle q U * unitIntegral F)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp
    (grid_average hq (Eventually.of_forall fun _ => hU) tendsto_id (regular_const hf hc) u))

end
end AffineElliott
end
