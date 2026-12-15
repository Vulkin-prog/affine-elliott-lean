module

public import AffineElliott.ArrayLaw
public import Chowla.Entropy.Haar

/-! # Domination of fixed residues on a compact slice -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}
open ErdosGRH
open Chowla (Signal)
variable {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ}

variable {M : ℕ}

def fiber (T : Slice Ω) (M r : ℕ) := {y | T.res (M-1) y = r}

theorem measurable_fiber (T : Slice Ω) (M r : ℕ) : MeasurableSet (fiber T M r) :=
  measurableSet_eq_fun (T.residue _) measurable_const

theorem IsLimit.residue (h : IsLimit μ T X s d) (hM : 0 < M) (r : ℕ) :
    Tendsto (fun i => logSum (fun n => if n % M = r then 1 else 0)
      ⌊T.lo*X i⌋₊ ⌊T.hi*X i⌋₊) atTop (𝓝 (μ.real (fiber T M r):ℂ)) := by
  have hm := h T.hi T.ordered le_rfl {(M-1,r)} (k:=0) Fin.elim0 Fin.elim0
  have he : base T T.hi {(M-1,r)} = fiber T M r := by
    ext y
    simp [base,fiber,(T.range y).2]
  rw [he] at hm
  simpa [product,monomial,mask,Nat.sub_add_cancel hM,integral_const,measureReal_def,
    Complex.real_smul] using hm

theorem residue_count (l b M r : ℕ) :
    #{n ∈ Ioc l b | n % M = r} ≤ b / M + 1 := by
  rw [← card_range (b/M+1)]
  refine card_le_card_of_injOn (fun n => n / M) ?_ ?_
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp hn).1).2))
  · intro n hn k hk he
    change n/M = k/M at he
    have he' := (mem_filter.mp hn).2.trans (mem_filter.mp hk).2.symm
    calc
      _ = n%M + M*(n/M) := (Nat.mod_add_div ..).symm
      _ = k%M + M*(k/M) := by rw [he,he']
      _ = _ := Nat.mod_add_div ..

theorem residue_bound (l b M r : ℕ) :
    ‖logSum (fun n => if n % M = r then 1 else 0) l b‖ ≤
    ((b/M:ℕ)+1:ℝ)/((l:ℝ)+1) := by
  simp only [logSum,ite_div,zero_div,← sum_filter]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => 1/((l:ℝ)+1)) ?_).trans
  · rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast residue_count l b M r) (by positivity)
  · intro n hn
    rw [norm_div,norm_one,Complex.norm_natCast]
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_of_lt (mem_Ioc.mp (mem_filter.mp hn).1).1)

theorem IsLimit.density (h : IsLimit μ T X s d) (hx : Tendsto X atTop atTop)
    (hr : 2*T.hi ≤ 5*T.lo) (hM : 0 < M) (r : ℕ) :
    μ.real (fiber T M r) ≤ 3/(M:ℝ) := by
  have hm := (h.residue hM r).norm
  rw [Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg] at hm
  apply le_of_tendsto hm
  have hp := T.pos
  filter_upwards [hx.eventually_ge_atTop (2*M/T.lo),hx.eventually_ge_atTop 0] with i hi hi'
  apply (residue_bound _ _ _ _).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : ((⌊T.hi*X i⌋₊ / M:ℕ):ℝ)*M ≤ T.hi*X i :=
    (show _ ≤ (⌊T.hi*X i⌋₊:ℝ) by exact_mod_cast Nat.div_mul_le_self _ _).trans
      (Nat.floor_le (mul_nonneg (hp.le.trans T.ordered) hi'))
  linarith [mul_le_mul_of_nonneg_right hr hi', (div_le_iff₀ hp).mp hi,
    Nat.lt_floor_add_one (T.lo*X i)]

variable [IsFiniteMeasure μ]

theorem IsLimit.res_lt (h : IsLimit μ T X s d) (hM : 0 < M) :
    ∀ᵐ y ∂μ, T.res (M-1) y < M := by
  have hz (r : ℕ) : ∀ᵐ y ∂μ, M ≤ r → T.res (M-1) y ≠ r := by
    by_cases hr : M ≤ r
    · have he : (fun n : ℕ => if n % M = r then (1:ℂ) else 0) = 0 :=
        funext (fun n => ite_eq_right ((Nat.mod_lt n hM).trans_le hr).ne)
      have ht := h.residue hM r
      rw [he] at ht
      simp only [logSum,Pi.zero_apply,zero_div,sum_const_zero] at ht
      have hn : μ (fiber T M r) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
          (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds))
      have hd' : ∀ᵐ y ∂μ, T.res (M-1) y ≠ r := by
        rw [ae_iff]
        simpa [fiber] using hn
      exact hd'.mono fun _ he' _ => he'
    · exact Eventually.of_forall fun _ h' => False.elim (hr h')
  filter_upwards [ae_all_iff.mpr hz] with y hy
  exact lt_of_not_ge fun he => hy _ he rfl

open Chowla.Entropy

theorem IsLimit.compare (h : IsLimit μ T X s d) (hx : Tendsto X atTop atTop)
    (hr : 2*T.hi ≤ 5*T.lo) (M : ℕ) [NeZero M] {F : ℕ → ℝ} (hF : ∀ r, 0 ≤ F r) :
    Integrable (fun y => F (T.res (M-1) y)) μ ∧
    (∫ y, F (T.res (M-1) y) ∂μ) ≤ 3 * Haar.mean M F := by
  have hM := NeZero.pos M
  let g (z : ZMod M) := (fiber T M z.val).indicator (fun _ => F z.val)
  have hi (z : ZMod M) : Integrable (g z) μ :=
    (integrable_const _).indicator (measurable_fiber ..)
  have he : (fun y => F (T.res (M-1) y)) =ᵐ[μ] fun y => ∑ z, g z y := by
    filter_upwards [h.res_lt hM] with y hy
    let z : ZMod M := T.res (M-1) y
    have hz : z.val = T.res (M-1) y := ZMod.val_natCast_of_lt hy
    rw [sum_eq_single z]
    · simp [g,fiber,hz]
    · intro a _ ha
      exact Set.indicator_of_notMem (fun h' => ha (ZMod.val_injective M
        ((show T.res (M-1) y = a.val from h').symm.trans hz.symm))) _
    · simp
  refine ⟨(integrable_finsetSum _ (fun z _ => hi z)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun z _ => hi z),Haar.mean,
    expect_eq_sum_div_card,card_univ,ZMod.card,← mul_div_assoc,mul_sum,sum_div]
  refine sum_le_sum fun z _ => ?_
  unfold g
  rw [integral_indicator (measurable_fiber ..),setIntegral_const,smul_eq_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (h.density hx hr hM _) (hF _)

theorem IsLimit.mass (h : IsLimit μ T X s d) (hx : Tendsto X atTop atTop)
    (hr : 2*T.hi ≤ 5*T.lo) : μ.real Set.univ ≤ 3 := by
  simpa using (h.compare hx hr 1 (F:=fun _ => 1) (fun _ => zero_le_one)).2

end LimitLaw

end
end AffineElliott
end
