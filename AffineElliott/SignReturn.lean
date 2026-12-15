module

public import AffineElliott.Candidate
public import AffineElliott.CompactSeparation
public import AffineElliott.LiouvilleBand

/-! # Pairing two logarithmic scales for the Liouville sign -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open CompactPrimes
variable {q : ℕ} [NeZero q] {d x t c K : ℝ}

/-- A phase and its square cannot both be close to -1. -/
theorem positive_at_one_scale (t : ℝ) (hx : 0 < x) :
    -1/2 ≤ (powerPhase t x).re ∨ -1/2 ≤ (powerPhase t (x*x)).re := by
  rw [powerPhase_re t hx,powerPhase_re t (mul_pos hx hx),log_mul hx.ne' hx.ne',
    ← two_mul,mul_left_comm,Real.cos_two_mul]
  by_cases h : -1/2 ≤ cos (t*log x)
  · exact Or.inl h
  right
  nlinarith

omit [NeZero q] in
theorem sign_charge (χ : DirichletCharacter ℂ q) (hx : 0 < x)
    (ht : |t| * d ≤ 1/4) (hs : -1/2 ≤ (powerPhase t x).re)
    {p : ℕ} (hp : p ∈ lane (1:ZMod q) (exp d*x) \ lane (1:ZMod q) x) :
    p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ exp d*x ∧ 1/4 ≤ charge liou (twist χ t) p * p := by
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := (lane_mem (by positivity)).mp hb
  have hh : x < (p:ℝ) := lt_of_not_ge fun e => hb' ((lane_mem hx.le).mpr ⟨h₁,h₂,e⟩)
  refine ⟨h₁,hh,h₃,?_⟩
  have hl := log_le_log (hx.trans hh) h₃
  rw [log_mul (exp_pos _).ne' hx.ne',log_exp] at hl
  have h := Complex.re_le_norm (powerPhase t x - powerPhase t p)
  rw [Complex.sub_re,norm_sub_rev] at h
  have hh' := h.trans ((power_difference t hx hh.le).trans ((mul_le_mul_of_nonneg_left
    (show log (p:ℝ)-log x ≤ d by linarith) (abs_nonneg _)).trans ht))
  rw [liou_charge h₁,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h₁.ne_zero),twist,h₂,map_one,
    one_mul,← arch_eq h₁.pos,← power_nat _ h₁.pos]
  linarith

omit [NeZero q] in
theorem sign_rise (χ : DirichletCharacter ℂ q) (hx' : 1 ≤ x) (hd : 0 < d)
    (ht : |t| * d ≤ 1/4) (hs : -1/2 ≤ (powerPhase t x).re)
    (hc : c*(exp d*x) ≤ ∑ p ∈ lane (1:ZMod q) (exp d*x) \ lane (1:ZMod q) x, log p) :
    c ≤ 4*log (exp d*x) *
      (distSq liou (twist χ t) (exp d*x) - distSq liou (twist χ t) x) := by
  have hx := zero_lt_one.trans_le hx'
  let y := exp d*x
  let S := lane (1:ZMod q) y \ lane (1:ZMod q) x
  let g := twist χ t
  have hy : 0 < y := mul_pos (exp_pos _) hx
  have hS : S ⊆ primes y \ primes x := by
    intro p hp
    obtain ⟨h₁,h₂,h₃,_⟩ := sign_charge χ hx ht hs hp
    exact mem_sdiff.mpr ⟨(primes_mem hy.le).mpr ⟨h₁,h₃⟩,
      fun e => h₂.not_ge ((primes_mem hx.le).mp e).2⟩
  have hn (p : ℕ) (hp : p ∈ S) : log p ≤ 4*log y * charge liou g p * y := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := sign_charge χ hx ht hs hp
    have h₅ : 1/4 ≤ charge liou g p * y := h₄.trans (mul_le_mul_of_nonneg_left h₃
      (charge_nonneg liou_phase.1 (twist_disk χ t) h₁))
    have hl := log_nonneg (hx'.trans (h₂.le.trans h₃))
    rw [mul_assoc (4*_)]
    exact (log_le_log (hx.trans h₂) h₃).trans ((by ring : log y = 4*log y*(1/4)).le.trans
      (mul_le_mul_of_nonneg_left h₅ (by positivity)))
  have hz : x ≤ y := le_mul_of_one_le_left hx.le (one_le_exp_iff.mpr hd.le)
  have hb := sum_le_sum_of_subset_of_nonneg (f:=charge liou g) hS (fun p hp _ =>
    charge_nonneg liou_phase.1 (twist_disk χ t) (mem_filter.mp (mem_sdiff.mp hp).1).2)
  have h₀ := hc.trans (sum_le_sum hn)
  rw [← sum_mul,← mul_sum] at h₀
  have h' := (le_of_mul_le_mul_right h₀ hy).trans
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (log_nonneg (hx'.trans hz))))
  rw [sum_sdiff_eq_sub (primes_mono hz)] at h'
  exact h'

theorem bounded_sign (q : ℕ) [NeZero q] (hK : 1 ≤ K) :
    ∀ᶠ y : ℝ in atTop, ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
      |t| ≤ K → K < distSq liou (twist χ t) y := by
  have hk := zero_lt_one.trans_le hK
  let d := 1/(4*K)
  have hd : 0 < d := by unfold d; positivity
  let P := fun n : ℕ => exp (d*n)
  have hp (n : ℕ) : 1 ≤ P n := one_le_exp_iff.mpr (by positivity)
  have hp' (n : ℕ) : P (n+1) = exp d * P n := by
    simp only [P,← exp_add,Nat.cast_add,Nat.cast_one]; congr 1; ring
  have mono : Monotone P := fun _ _ h => exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hd.le)
  have hg : Tendsto P atTop atTop := tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  obtain ⟨c,hc,hw⟩ := supply q hd
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hg.eventually hw)
  let F := fun n : ℕ => 1/((n:ℝ)+1)
  let C := c/(8*d)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N,hN,hn⟩ := ((eventually_ge_atTop m).and
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      (2*K/C+∑ n ∈ range m, F n))).exists
  have hu : 2*K < C * ∑ n ∈ Ico m N, F n := by
    rw [← div_lt_iff₀' hC]
    change 2*K/C+∑ n ∈ range m, F n < ∑ n ∈ range N, F n at hn
    rw [← sum_range_add_sum_Ico F hN] at hn
    linarith
  filter_upwards [eventually_ge_atTop (P (2*N))] with y hy χ t ht
  let D := fun n => distSq liou (twist χ t) (P n)
  have ha : Monotone D := fun i j h => distance_mono liou_phase.1.disk χ t (mono h)
  have hb (n) : 0 ≤ D n := sum_nonneg fun p h => charge_nonneg liou_phase.1
    (twist_disk _ _) (mem_filter.mp h).2
  have ht' : |t| * d ≤ 1/4 := by
    unfold d
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity)]
    linarith
  have hr (l : ℕ) (hl : m ≤ l) (hs : -1/2 ≤ (powerPhase t (P l)).re) :
      c ≤ 4*(d*((l:ℝ)+1)) * (D (l+1)-D l) := by
    have h := sign_rise χ (hp l) hd ht' hs (hm l hl 1 isUnit_one)
    rw [← hp',show log (P (l+1)) = d*((l:ℝ)+1) by simp [P]] at h
    exact h
  let T := fun n => D n + D (2*n)
  have hl : C * ∑ n ∈ Ico m N, F n ≤ T N - T m := by
    rw [mul_sum,← sum_Ico_sub T hN]
    refine sum_le_sum fun n h => ?_
    have h₁ := (mem_Ico.mp h).1
    obtain ⟨l,hm',hn',hs⟩ : ∃ l : ℕ, m ≤ l ∧ l ≤ 2*n ∧
        c ≤ 4*(d*((l:ℝ)+1)) * (T (n+1)-T n) := by
      rcases positive_at_one_scale t (zero_lt_one.trans_le (hp n)) with h|h
      · refine ⟨n,h₁,by omega,(hr n h₁ h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
        unfold T
        linarith [ha (by omega : 2*n ≤ 2*(n+1))]
      have h₂ : P (2*n) = P n*P n := by
        simp only [P,← exp_add,Nat.cast_mul,Nat.cast_ofNat]; congr 1; ring
      rw [← h₂] at h
      refine ⟨2*n,by omega,le_rfl,(hr _ (by omega) h).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
      unfold T
      linarith [ha (by omega : n ≤ n+1),ha (by omega : 2*n+1 ≤ 2*(n+1))]
    have h₀ : 0 ≤ T (n+1)-T n := sub_nonneg.mpr
      (add_le_add (ha (by omega : n ≤ n+1)) (ha (by omega : 2*n ≤ 2*(n+1))))
    have hl' : (l:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hn'
    unfold C F
    rw [div_mul_div_comm,mul_one,div_le_iff₀ (by positivity),mul_comm (T _-T _)]
    exact hs.trans (mul_le_mul_of_nonneg_right (by nlinarith) h₀)
  have hh : D (2*N) ≤ distSq liou (twist χ t) y := distance_mono liou_phase.1.disk χ t hy
  unfold T at hl
  linarith only [hu,hl,hh,ha (by omega : N ≤ 2*N),hb m,hb (2*m)]

theorem no_bounded_sign (hK : 1 ≤ K) :
    ∀ᶠ y : ℝ in atTop, ∀ c : Candidate, (c.q:ℝ) ≤ K → |c.t| ≤ K →
      K < distSq liou (twist c.χ c.t) y := by
  have h : ∀ᶠ y : ℝ in atTop, ∀ q ∈ Ioc 0 ⌈K⌉₊, ∀ χ : DirichletCharacter ℂ q,
      ∀ t : ℝ, |t| ≤ K → K < distSq liou (twist χ t) y := by
    refine (eventually_all_finset _).mpr fun q hq => ?_
    let _ : NeZero q := ⟨(mem_Ioc.mp hq).1.ne'⟩
    exact bounded_sign q hK
  exact h.mono fun y hi c hc => hi c.q (mem_Ioc.mpr
    ⟨c.pos,Nat.cast_le.mp (hc.trans (Nat.le_ceil K))⟩) c.χ c.t

end Directions

end
end AffineElliott
end
