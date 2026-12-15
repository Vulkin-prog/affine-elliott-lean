module

public import AffineElliott.PeriodicCubes

/-! # A fixed-period local factorization at every Gowers order -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3 MeasureTheory
open scoped BigOperators

def residueMoment (s q : ℕ) (U : ℕ → ℂ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    (gowersMoment s fun x : ZMod q => U x.val).re

variable {q m : ℕ} {U : ℕ → ℂ}

theorem residueMoment_eq [NeZero q] (s : ℕ) (U : ℕ → ℂ) :
    residueMoment s q U = (gowersMoment s fun x : ZMod q => U x.val).re := by
  simp only [residueMoment,dite_eq_right (NeZero.ne q)]

theorem residueMoment_nonneg (d q : ℕ) (U : ℕ → ℂ) : 0 ≤ residueMoment (d+1) q U := by
  by_cases he : q = 0
  · simp [residueMoment,he]
  let : NeZero q := ⟨he⟩
  rw [residueMoment_eq]
  exact gowersMoment_re_nonneg _ _

theorem residueMoment_le (d : ℕ) (hU : Weight q U) : residueMoment (d+1) q U ≤ 1 := by
  by_cases he : q = 0
  · simp [residueMoment,he]
  let : NeZero q := ⟨he⟩
  rw [residueMoment_eq,← gowersNorm_pow]
  exact pow_le_one₀ (gowersNorm_nonneg _ _) (gowersNorm_le_one _ _ (fun _ => hU.2 _))

def shiftedResidue (q a : ℕ) (U : ℕ → ℂ) := fun x : ZMod q => U ((a:ZMod q)+x).val

theorem shifted_moment [NeZero q] (a s : ℕ) (U : ℕ → ℂ) :
    gowersMoment s (shiftedResidue q a U) = gowersMoment s (fun x : ZMod q => U x.val) :=
  periodicTensor_shift (fun x : ZMod q => U x.val) a s

theorem shifted_nat [NeZero q] (hU : Weight q U) (a : ℕ) {n : ℤ} (hn : 0 ≤ n) :
    shiftedResidue q a U n = U (a+n.toNat) := by
  have he : (n:ZMod q) = n.toNat := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
  rw [shiftedResidue,he,← Nat.cast_add,ZMod.val_natCast]
  exact periodic_mod hU.1 _

theorem grid_block_moment [NeZero q] (hm : 0 < m) (hU : Weight q U)
    {V : ℕ → ℂ} {a : ℕ} {F : ℝ → ℂ} (d : ℕ)
    (h : ∀ j < m, V (a+j) = U (a+j) * F (j/(m:ℝ))) :
    (scaledCubeSum (d+1) m (residueBlock (shiftedResidue q a U) F m)).re =
    cubeDensity (d+1) m * blockGowers (d+1) V a m ^ (2^(d+1)) := by
  have h' : (Ico (0:ℤ) m).Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have he := supportedCubeSum_congr_on (d+1) (Ico (0:ℤ) m)
    (fun _ => residueBlock (shiftedResidue q a U) F m) (fun _ z => V (a+z.toNat)) (by
      intro ω z hz
      rw [mem_Ico] at hz
      rw [residueBlock,shifted_nat hU _ hz.1,h _ (by omega)])
  rw [scaledCubeSum,he,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re,
    ← finiteSupportGowersNorm_pow_mul_count
      (integerInterval_reflectsPairSums (3*m+1) 0 m (by omega)) h',cubeDensity,blockGowers]
  unfold BlockCube
  ring

theorem unit_grid_bound (hU : Weight q U) {V : ℕ → ℂ} {a : ℕ} {F : ℝ → ℂ}
    (hf : UnitAmplitude F) (h : ∀ j < m, V (a+j) = U (a+j) * F (j/(m:ℝ))) :
    ∀ n ∈ Ico a (a+m), ‖V n‖ ≤ 1 := by
  intro n hn
  rw [mem_Ico] at hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn.1
  have hj : j < m := by omega
  rw [h j hj,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hU.2 _)).trans (hf.2 _ ⟨by positivity,?_⟩)
  have mp : 0 < m := by omega
  exact (div_le_one (by positivity : 0 < (m:ℝ))).mpr (Nat.cast_le.mpr hj.le)

theorem normalize_moment {x y p : ℕ → ℝ} {L : ℝ} (hl : 0 < L)
    (hx : Tendsto x atTop (𝓝 L)) (hy : ∀ᶠ i in atTop, ‖y i‖ ≤ 1)
    (hp : Tendsto (fun i => x i * y i - p i) atTop (𝓝 0)) :
    Tendsto (fun i => y i - p i/L) atTop (𝓝 0) := by
  have he := (hp.sub (disk_mul_zero hy (show Tendsto (fun i => x i - L) atTop (𝓝 0) by
    simpa using hx.sub_const L))).div_const L
  rw [sub_zero,zero_div] at he
  apply he.congr'
  exact Eventually.of_forall fun i => by dsimp; field_simp; ring

variable {m a : ℕ → ℕ} {F : ℕ → ℝ → ℂ} {U V : ℕ → ℕ → ℂ}

/-- The start of the block may vary arbitrarily relative to the period.
The amplitude and all the periodic values may change with the index. -/
theorem cube_factor (hq : 0 < q) (hU : ∀ᶠ i in atTop, Weight q (U i))
    (hm : Tendsto m atTop atTop) (hf : RegularUnit F)
    (h : ∀ᶠ i in atTop, ∀ j < m i, V i (a i+j) = U i (a i+j) * F i (j/(m i:ℝ))) (d : ℕ) :
    Tendsto (fun i => blockGowers (d+1) (V i) (a i) (m i) ^ (2^(d+1)) -
      residueMoment (d+1) q (U i) * realCubeMoment (d+1) (F i)) atTop (𝓝 0) := by
  let : NeZero q := ⟨hq.ne'⟩
  let S := fun i => shiftedResidue q (a i) (U i)
  have hs := periodic_cube_limit hf hm (U:=S) (hU.mono fun _ hi _ => hi.2 _) (d+1)
  have hr := (Complex.continuous_re.tendsto _).comp hs
  rw [Complex.zero_re] at hr
  simp only [realCubeMoment,← mul_div_assoc]
  apply normalize_moment (unitVolume_pos _) ((cubeDensity_top _).comp hm)
  · filter_upwards [hU,hf.1,h] with i hi ht hi'
    rw [Real.norm_of_nonneg (pow_nonneg (blockGowers_nonneg _ _ _ _) _)]
    exact pow_le_one₀ (blockGowers_nonneg _ _ _ _)
      (blockGowers_le_one _ _ _ (unit_grid_bound hi ht hi'))
  apply hr.congr'
  filter_upwards [hm.eventually_gt_atTop 0,hU,h] with i hi hu hv
  simp only [Function.comp_apply,S,Complex.sub_re,Complex.mul_re,shifted_moment,
    gowersMoment_im_zero,zero_mul,sub_zero,residueMoment_eq]
  rw [grid_block_moment hi hu d hv]

theorem real_grid (hm : Tendsto m atTop atTop) (hf : RegularUnit F)
    (h : ∀ᶠ i in atTop, ∀ j < m i, V i (a i+j) = F i (j/(m i:ℝ))) (d : ℕ) :
    Tendsto (fun i => blockGowers (d+1) (V i) (a i) (m i) ^ (2^(d+1)) -
      realCubeMoment (d+1) (F i)) atTop (𝓝 0) := by
  have hw : Weight 1 (fun _ => 1) := ⟨fun _ => rfl,fun _ => norm_one.le⟩
  have he := cube_factor (q:=1) (U:=fun _ _ => 1) (a:=a) (V:=V) one_pos
    (Eventually.of_forall fun _ => hw) hm hf
    (h.mono fun i hi j hj => (hi j hj).trans (one_mul _).symm) d
  simpa only [residueMoment_eq,gowersMoment_const_one,Complex.one_re,one_mul] using he

theorem real_grid_constant {f : ℝ → ℂ} (hm : Tendsto m atTop atTop)
    (hf : UnitAmplitude f) (hc : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ᶠ i in atTop, ∀ j < m i, V i (a i+j) = f (j/(m i:ℝ))) (d : ℕ) :
    Tendsto (fun i => blockGowers (d+1) (V i) (a i) (m i) ^ (2^(d+1)))
      atTop (𝓝 (realCubeMoment (d+1) f)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (real_grid hm (regular_const hf hc) h d))

theorem realCube_bounds {f : ℝ → ℂ} (hf : UnitAmplitude f) (hc : ContinuousOn f (Set.Icc 0 1))
    (d : ℕ) : 0 ≤ realCubeMoment (d+1) f ∧ realCubeMoment (d+1) f ≤ 1 := by
  let V := fun m j : ℕ => f (j/(m:ℝ))
  have ht := real_grid_constant (V:=V) (a:=fun _ => 0) tendsto_id hf hc
    (Eventually.of_forall fun i j _ => by simp [V]) d
  refine ⟨ge_of_tendsto ht (Eventually.of_forall fun _ => pow_nonneg
    (blockGowers_nonneg _ _ _ _) _), le_of_tendsto ht ?_⟩
  apply Eventually.of_forall
  intro i
  refine pow_le_one₀ (blockGowers_nonneg _ _ _ _) (blockGowers_le_one _ _ _ ?_)
  exact unit_grid_bound (U:=fun _ => 1) (q:=1) ⟨fun _ => rfl,fun _ => norm_one.le⟩ hf
    fun j _ => by simp [V]

theorem realCube_one (s : ℕ) : realCubeMoment s (fun _ => 1) = 1 :=
  div_self (unitVolume_pos s).ne'

theorem periodic_grid (hq : 0 < q) (hU : ∀ᶠ i in atTop, Weight q (U i))
    (hm : Tendsto m atTop atTop) (a : ℕ → ℕ) (d : ℕ) :
    Tendsto (fun i => blockGowers (d+1) (U i) (a i) (m i) ^ (2^(d+1)) -
      residueMoment (d+1) q (U i)) atTop (𝓝 0) := by
  simpa only [realCube_one,mul_one] using cube_factor (a:=a) (V:=U) hq hU hm regular_one
    (Eventually.of_forall fun _ _ _ => (mul_one _).symm) d

end
end AffineElliott
end
