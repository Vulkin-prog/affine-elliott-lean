module

public import AffineElliott.ResidueCells
public import AffineElliott.L1Joint

/-! # Real cubes, their boundary and their product -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3 MeasureTheory
open scoped BigOperators

variable {s : ℕ}

abbrev CubeCoord (s : ℕ) := Option (Fin s)

def corner {G : Type} [AddCommGroup G] (x : CubeCoord s → G) (ω : Fin s → Bool) :=
  x none + cubeShift (fun j => x (some j)) ω

def baseCoord {G : Type} [Zero G] (s : ℕ) (x : G) : CubeCoord s → G
  | none => x
  | some _ => 0

@[simp] theorem corner_base {G : Type} [AddCommGroup G] (x : G) (ω : Fin s → Bool) :
    corner (baseCoord s x) ω = x := by
  simp [corner,baseCoord,cubeShift]

theorem corner_linear (ω : Fin s → Bool) :
    ∃ l : (CubeCoord s → ℝ) →ₗ[ℝ] ℝ, ∀ x, l x = corner x ω := by
  refine ⟨{ toFun := fun x => corner x ω, map_add' := ?_, map_smul' := ?_ },fun _ => rfl⟩
  · intro x y
    simp only [corner,cubeShift,Pi.add_apply,ite_add_zero, sum_add_distrib]
    abel
  intro c x
  simp [corner,cubeShift,mul_add,mul_sum]

theorem corner_continuous (ω : Fin s → Bool) :
    Continuous (fun x : CubeCoord s → ℝ => corner x ω) := by
  obtain ⟨l,hl⟩ := corner_linear ω
  simp_rw [← hl]
  exact l.continuous_of_finiteDimensional

theorem corner_avoid (s : ℕ) (t : ℝ) :
    ∀ᵐ x : CubeCoord s → ℝ, ∀ ω, corner x ω ≠ t := by
  rw [ae_all_iff]
  intro ω
  obtain ⟨l,hl⟩ := corner_linear ω
  let S := AffineSubspace.mk' (baseCoord s t) (LinearMap.ker l)
  have hS (x) : x ∈ S ↔ corner x ω = t := by
    simp only [S,AffineSubspace.mem_mk',vsub_eq_sub,LinearMap.mem_ker]
    rw [map_sub,hl,hl,corner_base,sub_eq_zero]
  have hn : S ≠ ⊤ := by
    intro h
    have he := (hS (baseCoord s (t+1))).mp (by rw [h]; trivial)
    rw [corner_base] at he
    linarith
  rw [ae_iff]
  exact measure_mono_null (fun x hx => (hS x).mpr (not_not.mp hx))
    (Measure.addHaar_affineSubspace volume S hn)

def cubeTensor (v : (Fin s → Bool) → ℂ) :=
  ∏ ω, conjugationPower (booleanWeight ω) (v ω)

theorem tensor_disk {v : (Fin s → Bool) → ℂ} (h : ∀ ω, ‖v ω‖ ≤ 1) : ‖cubeTensor v‖ ≤ 1 :=
  prod_unit_bound fun ω _ => (conjugationPower_norm _ _).trans_le (h ω)

theorem tensor_change {v w : (Fin s → Bool) → ℂ}
    (h : ∀ ω, ‖v ω‖ ≤ 1) (h' : ∀ ω, ‖w ω‖ ≤ 1) :
    ‖cubeTensor v - cubeTensor w‖ ≤ ∑ ω, ‖v ω - w ω‖ := by
  apply (prod_change univ (fun ω _ => (conjugationPower_norm _ _).trans_le (h ω))
    (fun ω _ => (conjugationPower_norm _ _).trans_le (h' ω))).trans
  exact sum_le_sum fun ω _ => by rw [← map_sub,conjugationPower_norm]

theorem tensor_mul (v w : (Fin s → Bool) → ℂ) :
    cubeTensor (fun ω => v ω * w ω) = cubeTensor v * cubeTensor w := by
  simp only [cubeTensor,map_mul,prod_mul_distrib]

theorem tensor_nz {v : (Fin s → Bool) → ℂ} (hv : cubeTensor v ≠ 0) (ω) : v ω ≠ 0 := by
  intro h
  apply hv
  apply prod_eq_zero (mem_univ ω)
  rw [h,map_zero]

def unitPad (F : ℝ → ℂ) := (Set.Ico (0:ℝ) 1).indicator F

def realTensor (F : ℝ → ℂ) (x : CubeCoord s → ℝ) :=
  cubeTensor fun ω => unitPad F (corner x ω)

def realCubeIntegral (s : ℕ) (F : ℝ → ℂ) :=
  ∫ x : CubeCoord s → ℝ, realTensor F x

def unitVolume (s : ℕ) := (realCubeIntegral s (fun _ => 1)).re

def realCubeMoment (s : ℕ) (F : ℝ → ℂ) :=
  (realCubeIntegral s F).re / unitVolume s

def UnitAmplitude (F : ℝ → ℂ) :=
  Measurable F ∧ ∀ u ∈ Set.Icc (0:ℝ) 1, ‖F u‖ ≤ 1

variable {F : ℝ → ℂ}

theorem UnitAmplitude.pad (hF : UnitAmplitude F) (x : ℝ) : ‖unitPad F x‖ ≤ 1 := by
  by_cases h : x ∈ Set.Ico (0:ℝ) 1
  · rw [unitPad,Set.indicator_of_mem h]
    exact hF.2 x ⟨h.1,h.2.le⟩
  simp [unitPad,h]

theorem conjugationPower_cont (n : ℕ) : Continuous (conjugationPower n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.star

theorem UnitAmplitude.meas (hF : UnitAmplitude F) :
    Measurable (fun x : CubeCoord s → ℝ => realTensor F x) := by
  refine Finset.measurable_fun_prod _ fun ω _ => ?_
  exact (conjugationPower_cont _).measurable.comp
    ((hF.1.indicator measurableSet_Ico).comp (corner_continuous ω).measurable)

def cubeBox (s : ℕ) : Set (CubeCoord s → ℝ) :=
  Set.Icc (fun _ => -2) (fun _ => 2)

theorem cubeBox_integrable (s : ℕ) (t : ℝ) :
    Integrable ((cubeBox s).indicator (fun _ => t)) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)

theorem realTensor_support {x : CubeCoord s → ℝ} (hx : realTensor F x ≠ 0)
    (ω : Fin s → Bool) : corner x ω ∈ Set.Ico (0:ℝ) 1 := by
  by_contra h
  exact tensor_nz hx ω (Set.indicator_of_notMem h _)

theorem realTensor_box {x y : CubeCoord s → ℝ} (hx : realTensor F x ≠ 0)
    (he : ∀ i, |x i - y i| ≤ 1) : y ∈ cubeBox s := by
  have h : x none ∈ Set.Ico (0:ℝ) 1 := by
    simpa [corner] using realTensor_support hx (fun _ => false)
  have hh (i : CubeCoord s) : -1 ≤ x i ∧ x i ≤ 1 := by
    rcases i with _ | i
    · exact ⟨le_trans (by norm_num) h.1,h.2.le⟩
    have ht : x none + x (some i) ∈ Set.Ico (0:ℝ) 1 := by
      simpa [corner] using realTensor_support hx (cubeAxis i)
    exact ⟨by linarith [ht.1,h.2],by linarith [ht.2,h.1]⟩
  exact ⟨fun i => by linarith [(hh i).1,(abs_le.mp (he i)).2],
    fun i => by linarith [(hh i).2,(abs_le.mp (he i)).1]⟩

theorem UnitAmplitude.dom (hF : UnitAmplitude F) {x y : CubeCoord s → ℝ}
    (he : ∀ i, |x i - y i| ≤ 1) :
    ‖realTensor F x‖ ≤ (cubeBox s).indicator (fun _ => (1:ℝ)) y := by
  by_cases h : y ∈ cubeBox s
  · rw [Set.indicator_of_mem h]
    exact tensor_disk fun _ => hF.pad _
  have h₀ : realTensor F x = 0 := by_contra fun hn => h (realTensor_box hn he)
  rw [Set.indicator_of_notMem h,h₀,norm_zero]

theorem UnitAmplitude.integrable (hF : UnitAmplitude F) :
    Integrable (fun x : CubeCoord s → ℝ => realTensor F x) :=
  (cubeBox_integrable s 1).mono' hF.meas.aestronglyMeasurable
    (Eventually.of_forall fun _ => hF.dom (fun _ => by simp))

theorem constant_unit : UnitAmplitude (fun _ => 1) :=
  ⟨measurable_const,fun _ _ => norm_one.le⟩

theorem realTensor_one {x : CubeCoord s → ℝ}
    (h : ∀ ω, corner x ω ∈ Set.Ico (0:ℝ) 1) :
    realTensor (fun _ => 1) x = 1 := by
  simp [realTensor,cubeTensor,unitPad,h]

theorem unitVolume_pos (s : ℕ) : 0 < unitVolume s := by
  let S := ⋂ ω : Fin s → Bool,
    (fun x : CubeCoord s → ℝ => corner x ω) ⁻¹' Set.Ioo (0:ℝ) 1
  have ho : IsOpen S := isOpen_iInter_of_finite fun ω => isOpen_Ioo.preimage (corner_continuous ω)
  have hn : S.Nonempty := ⟨baseCoord s (1/2),by norm_num [S,Set.mem_iInter]⟩
  have ht : 0 ≤ fun x : CubeCoord s → ℝ => (realTensor (fun _ => 1) x).re := by
    intro x
    by_cases he : realTensor (fun _ => 1) x = 0
    · simp [he]
    simp [realTensor_one (realTensor_support he)]
  have hi := constant_unit.integrable (s:=s)
  change 0 < RCLike.re (∫ x : CubeCoord s → ℝ, realTensor (fun _ => 1) x)
  rw [← integral_re hi]
  apply (integral_pos_iff_support_of_nonneg ht hi.re).mpr
  refine (ho.measure_pos volume hn).trans_le (measure_mono ?_)
  intro x hx
  have h (ω) : corner x ω ∈ Set.Ioo (0:ℝ) 1 := Set.mem_iInter.mp hx ω
  change (realTensor (fun _ => 1) x).re ≠ 0
  rw [realTensor_one (fun ω => ⟨(h ω).1.le,(h ω).2⟩)]
  simp

end
end AffineElliott
end
