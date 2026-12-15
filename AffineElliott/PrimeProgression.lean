module

public import AffineElliott.DivisorBudget
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Unbounded reciprocal mass in each reduced residue class -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ArithmeticFunction.vonMangoldt
variable {q : ℕ} [NeZero q] {a : ZMod q}

theorem prime_class_not_summable (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n:ZMod q) = a then (n:ℝ)⁻¹ else 0) := by
  intro h
  let f := fun (x : ℝ) (n : ℕ) => (x-1) * (residueClass a n / (n:ℝ)^x)
  let P := fun n : ℕ => if n.Prime ∧ (n:ZMod q) = a then (n:ℝ)⁻¹ else 0
  let R := fun n : ℕ => (if n.Prime then 0 else residueClass a n)/(n:ℝ)
  have hlim (n : ℕ) : Tendsto (fun x => f x n) (𝓝[>] 1) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [f]
    have hc : ContinuousAt (fun x => f x n) 1 := by
      unfold f
      have : 0 < (n:ℝ) := by positivity
      fun_prop (disch := positivity)
    simpa only [f,sub_self,zero_mul] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 1))
  have hr : ∀ᶠ x : ℝ in 𝓝[>] 1, x ∈ Set.Ioc 1 2 :=
    Ioc_mem_nhdsGT one_lt_two
  have hb : ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ n, ‖f x n‖ ≤ P n + R n := by
    filter_upwards [hr] with x hx n
    have hx' := sub_pos.mpr hx.1
    have h0 := residueClass_nonneg a n
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases hp : n.Prime
    · by_cases ha' : (n : ZMod q) = a
      · have hn : 0 < (n:ℝ) := by exact_mod_cast hp.pos
        simp only [P,R,hp,ha',and_self,ite_true,zero_div,add_zero,residueClass,
          Set.indicator_of_mem (show n ∈ {m : ℕ | (m:ZMod q) = a} from ha'),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
        rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)^x),
          show (n:ℝ)^x = n * (n:ℝ)^(x-1) by
            nth_rw 1 [show x = 1+(x-1) by ring]
            rw [Real.rpow_add hn,Real.rpow_one],inv_mul_cancel_left₀ hn.ne',
          Real.rpow_def_of_pos hn]
        linarith [Real.add_one_le_exp (log (n:ℝ)*(x-1))]
      · simp [P,R,hp,ha',residueClass,Set.indicator_apply]
    · simp only [P,R,hp,false_and,ite_false,zero_add]
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      refine (mul_le_of_le_one_left (by positivity : 0 ≤ residueClass a n / (n:ℝ)^x)
        (by linarith [hx.2] : x-1 ≤ 1)).trans ?_
      refine div_le_div_of_nonneg_left h0 (by positivity) ?_
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn) hx.1.le
  have ht := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ => (0:ℝ))
    (bound:=fun n => P n + R n) (h.add (summable_residueClass_non_primes_div a)) hlim hb
  simp only [tsum_zero] at ht
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have hx : Tendsto (fun x : ℝ => (x-1)*C) (𝓝[>] 1) (𝓝 0) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1) from tendsto_id).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 1)) |>.sub_const 1 |>.mul_const C)
  have hle : (q.totient:ℝ)⁻¹ ≤ 0+0 := by
    apply ge_of_tendsto (ht.add hx)
    filter_upwards [hr] with x hxx
    change (q.totient:ℝ)⁻¹ ≤ (∑' n, (x-1) * (residueClass a n / (n:ℝ)^x)) + (x-1)*C
    rw [tsum_mul_left]
    have h' := mul_le_mul_of_nonneg_left (hC hxx) (sub_pos.mpr hxx.1).le
    rw [mul_sub,mul_div_cancel₀ _ (sub_pos.mpr hxx.1).ne'] at h'
    linarith
  have ht' : 0 < (q.totient:ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  linarith

theorem prime_class_supply (ha : IsUnit a) (M : ℕ) (V : ℝ) :
    ∃ A : Finset ℕ, V < divMass A ∧ ∀ p ∈ A, p.Prime ∧ (p:ZMod q) = a ∧ M < p := by
  let F := fun n : ℕ => if n.Prime ∧ (n:ZMod q) = a then (n:ℝ)⁻¹ else 0
  by_contra! h
  apply prime_class_not_summable ha
  refine summable_of_sum_le (c:=V+∑ n ∈ Iic M, F n) (fun n => ?_) fun S => ?_
  · dsimp
    split <;> positivity
  let A := (S \ Iic M).filter (fun n : ℕ => n.Prime ∧ (n:ZMod q) = a)
  have he : divMass A ≤ V := by
    by_contra! he
    obtain ⟨p,hp,hp'⟩ := h A he
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hp
    exact (mem_sdiff.mp h₁).2 (mem_Iic.mpr (hp' h₂ h₃))
  change ∑ n ∈ S, F n ≤ _
  rw [← sum_sdiff (show S ∩ Iic M ⊆ S from inter_subset_left),
    show S \ (S ∩ Iic M) = S \ Iic M by ext n; simp]
  apply add_le_add _ (sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ => by
    dsimp [F]; split <;> positivity)
  simpa only [divMass,Chowla.Divisors.mass,A,sum_filter] using he

end
end AffineElliott
end
