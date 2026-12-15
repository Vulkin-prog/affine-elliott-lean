module

public import AffineElliott.LatticeMean
public import AffineElliott.PeriodicCubes
public import AffineElliott.CenteredRows

/-! # Exact residue quadrature on a real dilating scale -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {B C x : ℝ} {X Y : ℕ → ℝ} {q : ℕ}
    {f g : (ι → ℤ) → ℂ} {U V : ℕ → (ι → ℤ) → ℂ}
open scoped BigOperators
variable [NeZero q]

def tileValue (x : ℝ) (r : ι → ZMod q) (f : (ι → ℤ) → ℂ) (z : ι → ℝ) :=
  (floorRatio x)^Fintype.card ι * f (residuePoint ⌊x⌋₊ r z)

def realMean (q : ℕ) [NeZero q] (F : (ι → ZMod q) → (ι → ℝ) → ℂ) :=
  (∑ r, ∫ z, F r z) / (q:ℂ)^Fintype.card ι

theorem tileValue_integrable (r : ι → ZMod q) (hx : 1 ≤ x)
    (hf : Function.HasFiniteSupport f) : Integrable (tileValue x r f) := by
  have hm : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hp : ∀ z, f z ≠ 0 → ∃ a : ↥hf.toFinset, a.val = z :=
    fun z hz => ⟨⟨z,hf.mem_toFinset.mpr hz⟩,rfl⟩
  exact (residue_integrable hm r Subtype.val_injective hp).const_mul _

theorem quadrature (q : ℕ) [NeZero q] (hx : 1 ≤ x)
    (hf : Function.HasFiniteSupport f) :
    latticeMean x f = realMean q (fun r => tileValue x r f) := by
  have hm : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hp : ∀ z, f z ≠ 0 → ∃ a : ↥hf.toFinset, a.val = z :=
    fun z hz => ⟨⟨z,hf.mem_toFinset.mpr hz⟩,rfl⟩
  have hsum : (∑ a : ↥hf.toFinset, f a.val) = ∑ᶠ p, f p := by
    rw [finsum_eq_sum_of_support_subset _ (show Function.support f ⊆
      (hf.toFinset : Set (ι → ℤ)) from fun _ h => hf.mem_toFinset.mpr h)]
    exact sum_attach _ _
  simp only [realMean,tileValue,integral_const_mul,← mul_sum]
  rw [residue_quadrature q hm Subtype.val_injective hp,hsum,latticeMean,floorRatio,div_pow,div_pow]
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hm' : (⌊x⌋₊:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hx).ne'
  field_simp

omit [NeZero q] in
theorem ratio_limit : Tendsto floorRatio atTop (𝓝 1) := by
  unfold floorRatio
  simpa only [Function.comp_def,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast] using (Complex.continuous_ofReal.tendsto 1).comp
      (tendsto_nat_floor_div_atTop (R:=ℝ))

omit [Fintype ι] in
theorem reduce_residue (m : ℕ) (r : ι → ZMod q) (z : ι → ℝ) :
    reduce q (residuePoint m r z) = r := funext fun j => cellPoint_mod m (r j) (z j)

omit [Fintype ι] in
theorem grid_limit (hX : Tendsto X atTop atTop) (r : ι → ZMod q) (z : ι → ℝ) :
    Tendsto (fun i => scaled (X i) (residuePoint ⌊X i⌋₊ r z)) atTop (𝓝 z) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hm := (tendsto_nat_floor_atTop (α:=ℝ)).comp hX
  have h := (cellPoint_limit hm (r j) (z j)).mul (tendsto_nat_floor_div_atTop.comp hX)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [hm.eventually_gt_atTop 0] with i hi
  change 0 < ⌊X i⌋₊ at hi
  simp only [scaled,residuePoint,Function.comp_def,← mul_div_assoc,div_mul_cancel₀ _
    (show (⌊X i⌋₊:ℝ) ≠ 0 by positivity)]

theorem tile_bound (r : ι → ZMod q) (hx : (q:ℝ) ≤ x)
    (hB : 0 ≤ B) (hf : Confined x B f)
    (hu : ∀ p, ‖f p‖ ≤ C) (hC : 0 ≤ C) (z : ι → ℝ) :
    ‖tileValue x r f z‖ ≤ (Metric.closedBall (0 : ι → ℝ) (2*B+1)).indicator (fun _ => C) z := by
  have hm := Nat.le_floor hx
  have hq := NeZero.pos q
  have hm' := hq.trans_le hm
  have hx' : 0 < x := (Nat.cast_pos.mpr hq).trans_le hx
  let p := residuePoint ⌊x⌋₊ r z
  by_cases he : f p = 0
  · rw [tileValue,show f (residuePoint ⌊x⌋₊ r z) = 0 from he,mul_zero,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hC) _
  have hs := hf p he
  have hz : z ∈ Metric.closedBall (0 : ι → ℝ) (2*B+1) := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    have h := (norm_le_pi_norm _ j).trans hs
    rw [scaled,Real.norm_eq_abs,abs_div,abs_of_pos hx',div_le_iff₀ hx'] at h
    have h₁ := (cellPoint_close hm' (r j) (z j)).trans
      ((div_le_one (by positivity : 0 < (⌊x⌋₊:ℝ))).mpr (Nat.cast_le.mpr hm))
    have h₂ : |(p j:ℝ) / ⌊x⌋₊| ≤ 2*B := by
      rw [abs_div,abs_of_pos (by positivity : 0 < (⌊x⌋₊:ℝ)),div_le_iff₀ (by positivity)]
      have hh : x ≤ 2 * (⌊x⌋₊:ℝ) := by
        linarith [Nat.lt_floor_add_one x,show (1:ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hm']
      exact h.trans ((mul_le_mul_of_nonneg_left hh hB).trans_eq (by ring))
    rw [Real.norm_eq_abs]
    exact (abs_sub_abs_le_abs_sub (z j) ((p j:ℝ)/⌊x⌋₊) |>.trans
      ((abs_sub_comm _ _).le.trans h₁) |>
      sub_le_iff_le_add.mp).trans (by linarith)
  rw [Set.indicator_of_mem hz,tileValue,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (floorRatio_bound hx'))).trans (hu _)

end Directions

end
end AffineElliott
end
