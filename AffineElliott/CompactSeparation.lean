module

public import AffineElliott.NarrowPrimes
public import AffineElliott.RepelBand

/-! # Separating bounded twists with the fixed-progression prime number theorem -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace CompactPrimes
variable {q b : ℕ} [NeZero q] [NeZero b] {χ : DirichletCharacter ℂ q}
  {ψ : DirichletCharacter ℂ b} {s t x d c K : ℝ}

theorem rise (ha : ¬Aligned χ ψ) (hx' : 1 ≤ x) (hd : 0 < d) (ht : |s-t| * d ≤ 1/2)
    (hc : ∀ a : ZMod (q*b), IsUnit a →
      c*(exp d*x) ≤ ∑ p ∈ lane a (exp d*x) \ lane a x, log p) :
    c ≤ 2*log (exp d*x) *
      (distSq (twist χ s) (twist ψ t) (exp d*x) - distSq (twist χ s) (twist ψ t) x) := by
  have hx := zero_lt_one.trans_le hx'
  obtain ⟨a,hu,h⟩ := one_lane (mt quotient_principal.mp ha) hx ht
  let y := exp d*x
  let S := lane a y \ lane a x
  let f := twist χ s
  let g := twist ψ t
  have hy : 0 < y := by unfold y;positivity
  have hs : S ⊆ primes y \ primes x := by
    intro p hp
    obtain ⟨h₁,_,h₂,h₃,_⟩ := h p hp
    exact mem_sdiff.mpr ⟨(primes_mem hy.le).mpr ⟨h₁,h₃⟩,
      fun e => h₂.not_ge ((primes_mem hx.le).mp e).2⟩
  have hn (p : ℕ) (hp : p ∈ S) : log p ≤ 2*log y * charge f g p * y := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h p hp
    rw [twist_quotient χ ψ _ _ h₁.pos h₂] at h₅
    have hy' := (show (1:ℝ) ≤ p by exact_mod_cast h₁.pos).trans h₄
    have hl := log_nonneg hy'
    have h₆ : 1/2 ≤ charge f g p * y := by
      have hl' := charge_nonneg (twist_disk χ s) (twist_disk ψ t) h₁
      apply le_trans _ (mul_le_mul_of_nonneg_left h₄ hl')
      rw [charge,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h₁.ne_zero)]
      linarith
    rw [mul_assoc (2*_)]
    exact (log_le_log (hx.trans h₃) h₄).trans ((by ring : log y = 2*log y*(1/2)).le.trans
      (mul_le_mul_of_nonneg_left h₆ (by positivity)))
  have hz : x ≤ y := le_mul_of_one_le_left hx.le (one_le_exp_iff.mpr hd.le)
  have hxl := hx'.trans hz
  have hb := sum_le_sum_of_subset_of_nonneg (f:=charge f g) hs (fun p hp _ =>
    charge_nonneg (twist_disk χ s) (twist_disk ψ t) (mem_filter.mp (mem_sdiff.mp hp).1).2)
  have h₀ := (hc a hu).trans (sum_le_sum hn)
  rw [← sum_mul,← mul_sum] at h₀
  have h' := (le_of_mul_le_mul_right h₀ hy).trans
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (log_nonneg hxl)))
  rw [sum_sdiff_eq_sub (primes_mono hz)] at h'
  exact h'


theorem separate (q b : ℕ) [NeZero q] [NeZero b] (hK : 1 ≤ K) :
    ∀ᶠ y : ℝ in atTop, ∀ χ : DirichletCharacter ℂ q, ∀ ψ : DirichletCharacter ℂ b,
      ¬Aligned χ ψ → ∀ s t : ℝ, |s| ≤ K → |t| ≤ K →
      4*K < distSq (twist χ s) (twist ψ t) y := by
  have hk := zero_lt_one.trans_le hK
  let d := 1/(4*K)
  have hd : 0 < d := by unfold d;positivity
  let P := fun n : ℕ => exp (d*n)
  have hp (n : ℕ) : 1 ≤ P n := one_le_exp_iff.mpr (by positivity)
  have hp' (n : ℕ) : P (n+1) = exp d * P n := by
    simp only [P,← exp_add,Nat.cast_add,Nat.cast_one];congr 1;ring
  have hg : Tendsto P atTop atTop := tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  obtain ⟨c,hc,hw⟩ := supply (q*b) hd
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hg.eventually hw)
  let F := fun n : ℕ => 1/((n:ℝ)+1)
  let C := c/(2*d)
  have hC : 0 < C := by unfold C;positivity
  obtain ⟨N,hN,hn⟩ := ((eventually_ge_atTop m).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      (4*K/C+∑ n ∈ range m, F n))).exists
  have hu : 4*K < C * ∑ n ∈ Ico m N, F n := by
    rw [← div_lt_iff₀' hC]
    change 4*K/C+∑ n ∈ range m, F n < ∑ n ∈ range N, F n at hn
    rw [← sum_range_add_sum_Ico F hN] at hn
    linarith
  filter_upwards [eventually_ge_atTop (P N)] with y hy χ ψ ha s t hs ht
  let D := fun n => distSq (twist χ s) (twist ψ t) (P n)
  have hs' : |s-t| * d ≤ 1/2 := by
    unfold d
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    linarith [abs_sub s t]
  have hl : C * ∑ n ∈ Ico m N, F n ≤ D N - D m := by
    rw [mul_sum,← sum_Ico_sub D hN]
    refine sum_le_sum fun n h => ?_
    have hu' := rise ha (hp n) hd hs' (hm n (mem_Ico.mp h).1)
    rw [← hp',show log (P (n+1)) = d*((n:ℝ)+1) by simp [P]] at hu'
    unfold C F D
    rw [div_mul_div_comm,mul_one,div_le_iff₀ (by positivity)]
    exact hu'.trans_eq (by ring)
  have hm' : 0 ≤ D m := sum_nonneg fun p h => charge_nonneg
    (twist_disk _ _) (twist_disk _ _) (mem_filter.mp h).2
  exact (hu.trans_le (hl.trans (sub_le_self _ hm'))).trans_le
    (distance_mono (twist_disk χ s).disk ψ t hy)

end CompactPrimes

/-- At bounded levels and heights two competing fits must induce the
same character. Agreement of the two inputs is only needed below the
comparison cutoff. -/
theorem compact_alignment {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ y : ℝ in atTop, ∀ f g : ℕ → ℂ, CompleteDisk f → CompleteDisk g →
    (∀ p ∈ primes y, f p = g p) → ∀ q b : ℕ, 0 < q → 0 < b →
    (q:ℝ) ≤ K → (b:ℝ) ≤ K → ∀ χ : DirichletCharacter ℂ q, ∀ ψ : DirichletCharacter ℂ b,
    ∀ s t : ℝ, |s| ≤ K → |t| ≤ K → distSq f (twist χ s) y ≤ K →
     distSq g (twist ψ t) y ≤ K → Aligned χ ψ := by
  have h : ∀ᶠ y : ℝ in atTop, ∀ q ∈ Ioc 0 ⌈K⌉₊, ∀ b ∈ Ioc 0 ⌈K⌉₊,
      ∀ χ : DirichletCharacter ℂ q, ∀ ψ : DirichletCharacter ℂ b, ¬Aligned χ ψ →
      ∀ s t : ℝ, |s| ≤ K → |t| ≤ K → 4*K < distSq (twist χ s) (twist ψ t) y := by
    refine (eventually_all_finset _).mpr fun q hq => (eventually_all_finset _).mpr fun b hb => ?_
    let _ : NeZero q := ⟨(mem_Ioc.mp hq).1.ne'⟩
    let _ : NeZero b := ⟨(mem_Ioc.mp hb).1.ne'⟩
    exact CompactPrimes.separate q b hK
  filter_upwards [h,eventually_ge_atTop 0] with y hi hy f g hf hg hh q b hq hb hq' hb'
    χ ψ s t hs ht hd he
  by_contra ha
  have hl := hi q (mem_Ioc.mpr ⟨hq,Nat.cast_le.mp (hq'.trans (Nat.le_ceil K))⟩) b
    (mem_Ioc.mpr ⟨hb,Nat.cast_le.mp (hb'.trans (Nat.le_ceil K))⟩) χ ψ ha s t hs ht
  have hu := high_difference (P:=0) hy hf hg hh χ ψ s t
  rw [show highPrimes 0 y = primes y by simp [highPrimes]] at hu
  change distSq (twist χ s) (twist ψ t) y ≤ _ at hu
  linarith

end
end AffineElliott
end
