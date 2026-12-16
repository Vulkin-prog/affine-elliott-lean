module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import AffineElliott.Model

/-! # Finding a small phase shift by averaging over logarithmic bands -/
open Finset Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott.Frequency
@[expose] public section


/-- On the unit interval the frequency is measured in radians. -/
def wave (v u : ℝ) := Complex.exp ((Complex.I * (v:ℂ)) * u)

theorem wave_eq (v u : ℝ) : wave v u = Complex.exp (Complex.I * ↑(v*u)) := by
  simp [wave, mul_assoc]

@[simp] theorem wave_norm (v u : ℝ) : ‖wave v u‖ = 1 := by
  rw [wave_eq, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem wave_sub (v w u : ℝ) : wave v u * conj (wave w u) = wave (v-w) u := by
  rw [wave,wave,wave,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

def osc (v : ℝ) := ∫ u in (0:ℝ)..1, wave v u

theorem osc_one (v : ℝ) : ‖osc v‖ ≤ 1 := by
  simpa [osc] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := 1) (f := wave v) (by simp)

theorem osc_far (v T : ℝ) (h : 0 < T) (hv : T ≤ |v|) : ‖osc v‖ ≤ 2/T := by
  have hv' := abs_pos.mp (h.trans_le hv)
  have he : osc v = (wave v 1 - wave v 0) / (Complex.I * v) :=
    integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hv'))
  rw [he, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div₀ (by norm_num) ?_ h hv
  simpa [one_add_one_eq_two] using (norm_sub_le (wave v 1) (wave v 0))

variable {ι : Type*}

def block (s : Finset ι) (a : ι → ℂ) (v : ι → ℝ) (u : ℝ) : ℂ :=
  ∑ p ∈ s, a p * wave (v p) u

theorem continuous_block (s : Finset ι) (a : ι → ℂ) (v : ι → ℝ) :
    Continuous (block s a v) := by
  unfold block wave
  fun_prop

theorem energy_eq (s : Finset ι) (a : ι → ℂ) (v : ι → ℝ) :
    Complex.ofReal (∫ u in (0:ℝ)..1, ‖block s a v u‖^2) =
      ∑ p ∈ s, ∑ q ∈ s, a p * conj (a q) * osc (v p - v q) := by
  have h (u : ℝ) : ((‖block s a v u‖^2 : ℝ) : ℂ) =
      ∑ p ∈ s, ∑ q ∈ s, a p * conj (a q) * wave (v p - v q) u := by
    rw [Complex.sq_norm,← Complex.mul_conj,block,map_sum,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [map_mul,← wave_sub]
    ring
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [h]
  have hi (p q : ι) : IntervalIntegrable (fun u => a p * conj (a q) *
      wave (v p - v q) u) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  have hi' (p : ι) : IntervalIntegrable (fun u => ∑ q ∈ s, a p * conj (a q) *
      wave (v p - v q) u) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop
  rw [intervalIntegral.integral_finsetSum (fun p _ => hi' p)]
  refine sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun q _ => hi p q)]
  exact sum_congr rfl fun q _ => intervalIntegral.integral_const_mul _ _

/-- Frequencies separated by at least T cost 2/T in the integral.
We only need a bound on the mass within T of each frequency. -/
theorem energy {s : Finset ι} {a : ι → ℂ} {v : ι → ℝ} {M N T : ℝ}
    (hm : (∑ p ∈ s, ‖a p‖) ≤ M) (hn : 0 ≤ N) (ht : 0 < T)
    (hc : ∀ p ∈ s, (∑ q ∈ s with |v p - v q| < T, ‖a q‖) ≤ N/T) :
    (∫ u in (0:ℝ)..1, ‖block s a v u‖^2) ≤ M * (N + 2*M) / T := by
  have hm₀ := le_trans (sum_nonneg (fun p (_ : p ∈ s) => norm_nonneg (a p))) hm
  have h (p : ι) (hp : p ∈ s) :
      (∑ q ∈ s, ‖a q‖ * ‖osc (v p - v q)‖) ≤ (N + 2*M)/T := by
    calc
      _ ≤ ∑ q ∈ s, ((if |v p - v q| < T then ‖a q‖ else 0) + 2/T * ‖a q‖) := by
        refine sum_le_sum fun q _ => ?_
        split_ifs with hq
        · exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (osc_one _))
            (le_add_of_nonneg_right (by positivity))
        · rw [zero_add,mul_comm]
          exact mul_le_mul_of_nonneg_right (osc_far _ T ht (le_of_not_gt hq)) (norm_nonneg _)
      _ ≤ N/T + 2/T*M := by
        rw [sum_add_distrib,← sum_filter,← mul_sum]
        exact add_le_add (hc p hp) (mul_le_mul_of_nonneg_left hm (by positivity))
      _ = _ := by ring
  calc
    _ ≤ ‖Complex.ofReal (∫ u in (0:ℝ)..1, ‖block s a v u‖^2)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      apply le_abs_self
    _ ≤ ∑ p ∈ s, ‖a p‖ * ((N + 2*M)/T) := by
      rw [energy_eq]
      refine le_trans (norm_sum_le ..) (sum_le_sum fun p hp => ?_)
      refine le_trans (norm_sum_le ..) ?_
      simp only [norm_mul, RCLike.norm_conj, mul_assoc,← mul_sum]
      exact mul_le_mul_of_nonneg_left (h p hp) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, mul_div_assoc M]
      exact mul_le_mul_of_nonneg_right hm (by positivity)

/-- The choice works for every final shell. The proof first bounds
each finite average, then intersects the nested compact sets. -/
theorem simultaneous {f : ℕ → ℝ → ℂ} {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ j, Continuous (f j))
    (he : ∀ j, (∫ u in (0:ℝ)..1, ‖f j u‖^2) ≤ K / 4^j) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∀ n : ℕ, (∑ j ∈ range n, ‖f j u‖) ≤ K + 1 := by
  have hnorm (j : ℕ) : IntervalIntegrable (fun u => ‖f j u‖) volume 0 1 :=
    (hf j).norm.intervalIntegrable _ _
  have hcost (j : ℕ) : (∫ u in (0:ℝ)..1, ‖f j u‖) ≤ ((K+1)/2) * (1/2:ℝ)^j := by
    let b := (2:ℝ)^j
    have hb : 0 < b := by unfold b; positivity
    have h4 : (4:ℝ)^j = b*b := by unfold b; rw [←mul_pow]; norm_num
    have h1 : (1/2:ℝ)^j = 1/b := by rw [div_pow,one_pow]
    have hb' (x : ℝ) : x ≤ b/2*x^2+1/(2*b) := by
      rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 2*b)]
      nlinarith only [sq_nonneg (b*x-1)]
    have H := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
      (g := fun u => b/2*‖f j u‖^2+1/(2*b)) zero_le_one (hnorm j)
      ((((hf j).norm.pow 2).const_mul _).add continuous_const |>.intervalIntegrable _ _)
      (fun u _ => hb' _)
    rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,sub_zero,one_smul] at H
    · refine H.trans (le_trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (he j) (by positivity : 0 ≤ b/2)) _) ?_)
      rw [h4,h1]
      exact le_of_eq (by field_simp)
    · exact (((hf j).norm.pow 2).const_mul _).intervalIntegrable _ _
    · exact intervalIntegrable_const
  let S (n : ℕ) (u : ℝ) := ∑ j ∈ range n, ‖f j u‖
  have hs (n : ℕ) : Continuous (S n) := by
    unfold S
    exact continuous_finsetSum _ fun j _ => (hf j).norm
  let E (n : ℕ) := Set.Icc (0:ℝ) 1 ∩ {u | S n u ≤ K+1}
  have hc (n) : IsClosed (E n) := isClosed_Icc.inter (isClosed_le (hs n) continuous_const)
  have hdec (n) : E (n+1) ⊆ E n := by
    rintro u ⟨hu,hu'⟩
    refine ⟨hu, le_trans ?_ (show S (n+1) u ≤ K+1 from hu')⟩
    simp [S,sum_range_succ]
  have hne (n) : (E n).Nonempty := by
    obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)) (hs n).continuousOn
    refine ⟨v,hv,?_⟩
    change S n v ≤ K+1
    calc
      _ = ∫ _ in (0:ℝ)..1, S n v := by simp
      _ ≤ ∫ u in (0:ℝ)..1, S n u := intervalIntegral.integral_mono_on zero_le_one
        intervalIntegrable_const ((hs n).intervalIntegrable _ _) (fun _ hu => hmin hu)
      _ ≤ ∑ j ∈ range n, ((K+1)/2) * (1/2:ℝ)^j := by
        unfold S
        rw [intervalIntegral.integral_finsetSum (fun j _ => hnorm j)]
        exact sum_le_sum (fun j _ => hcost j)
      _ ≤ K+1 := by
        rw [← mul_sum]
        have hg : ∑ j ∈ range n, (1/2:ℝ)^j ≤ 2 := by
          linarith [geom_sum_mul (1/2:ℝ) n, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
        linarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (K+1)/2)]
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
    hdec hne (isCompact_Icc.of_isClosed_subset (hc 0) Set.inter_subset_left) hc
  exact ⟨u,(Set.mem_iInter.mp hu 0).1,fun n => (Set.mem_iInter.mp hu n).2⟩

end
end AffineElliott.Frequency
end
