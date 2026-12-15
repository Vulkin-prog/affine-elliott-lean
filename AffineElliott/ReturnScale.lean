module

public import AffineElliott.SimultaneousApprox
public import AffineElliott.Windows
public import Mathlib.NumberTheory.Chebyshev

/-! # Simultaneous returns through log X times the square root of log log X -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X L R η : ℝ}

def returnCut (X : ℝ) := log X * √(log (log X))

def returnMesh (X : ℝ) := ⌈(log (log X))^2⌉₊

def returnError (X : ℝ) := 2*π/(log (log X))^2

theorem log_le_return (hX : 1 < X) (hl : 1 ≤ log (log X)) : log X ≤ returnCut X :=
  le_mul_of_one_le_right (log_pos hX).le (Real.one_le_sqrt.mpr hl)

theorem return_grows : Tendsto returnCut atTop atTop :=
  tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_gt_atTop 1,loglog_grows.eventually_ge_atTop 1]
      with X hx hl using log_le_return hx hl) tendsto_log_atTop

theorem prime_card : ∀ᶠ z : ℝ in atTop, ((primes z).card:ℝ) ≤ 5*z/log z := by
  filter_upwards [Chebyshev.eventually_primeCounting_le (ε:=1) one_pos,
    eventually_gt_atTop 1] with z he hz
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range] at he
  have hl := log_pos hz
  exact he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [log_le_self (by norm_num : (0:ℝ) ≤ 4)])
      (zero_lt_one.trans hz).le) hl.le)

theorem mesh_cost (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, log (⌈R^2⌉₊:ℝ) ≤ η*√R := by
  have ht : Tendsto (fun R => √R) atTop atTop := tendsto_sqrt_atTop
  filter_upwards [ht.eventually (loglog_little (show 0 < η/4 by positivity) (log 2/4)),
    eventually_ge_atTop 1] with R he hr
  have hr₀ := zero_lt_one.trans_le hr
  have hh : (⌈R^2⌉₊:ℝ) ≤ 2*R^2 := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ R^2),one_le_pow₀ hr (n:=2)]
  have hm := log_le_log ((by positivity : 0 < R^2).trans_le (Nat.le_ceil _)) hh
  rw [log_mul (by norm_num) (by positivity),log_pow] at hm
  change log √R + log 2/4 < η/4*√R at he
  rw [log_sqrt hr₀.le] at he
  push_cast at hm
  linarith

theorem return_budget (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, (returnMesh X:ℝ)^(primes (returnCut X)).card ≤ X^η := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_gt_atTop 1,
    loglog_grows.eventually_ge_atTop 1,return_grows.eventually prime_card,
    loglog_grows.eventually (mesh_cost (show 0 < η/5 by positivity))]
    with X hx hL hR hc hm
  let R := log (log X)
  let L := log X
  have hr : 0 < R := log_pos hL
  have hl : 0 < L := log_pos hx
  have hs : 0 < (returnMesh X:ℝ) := (pow_pos hr 2).trans_le (Nat.le_ceil _)
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow (zero_lt_one.trans hx)]
  have hh := log_le_log hl (log_le_return hx hR)
  have hc' : ((primes (returnCut X)).card:ℝ) * R ≤ 5 * (L * √R) :=
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ((le_div_iff₀ (hr.trans_le hh)).mp hc)
  apply (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans
  change _ * (η / 5 * √R) ≤ η * L
  apply le_of_mul_le_mul_right _ hr
  have ht := mul_le_mul_of_nonneg_right hc' (show 0 ≤ η/5*√R by positivity)
  rw [show 5*(L*√R)*(η/5*√R) = η*L*R by
    calc
      _ = η*L*(√R)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hr.le]] at ht
  linarith only [ht]

/-- These choices work simultaneously for every smaller cutoff. -/
theorem many_returns (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∃ t : ℝ, X^((1:ℝ)/4) ≤ t ∧ t ≤ X^(1/4+η) ∧
      ∀ p ∈ primes (returnCut X), ‖arch t p-1‖ ≤ returnError X := by
  filter_upwards [return_budget hη,eventually_gt_atTop 0,loglog_grows.eventually_gt_atTop 0]
    with X hb hx hl
  have hm : 0 < (returnMesh X:ℝ) := (pow_pos hl 2).trans_le (Nat.le_ceil _)
  obtain ⟨t,ht,ht',he⟩ := simultaneous_return (rpow_pos_of_pos hx (1/4)) (returnCut X)
    (Nat.cast_pos.mp hm)
  refine ⟨t,ht,ht'.trans ?_,fun p hp => (he p hp).trans ?_⟩
  · rw [rpow_add hx]
    gcongr
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hl _) (Nat.le_ceil _)

end
end AffineElliott
end
