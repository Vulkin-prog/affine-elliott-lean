module

public import AffineElliott.TwistedMean

/-! # Inclusion-exclusion on the rough part -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ArithmeticFunction (moebius abs_moebius_le_one)

def muC (d : ℕ) : ℂ := moebius d

def roughMu (y : ℝ) (d : ℕ) := if smooth y d = 1 then muC d else 0

theorem mu_norm (d : ℕ) : ‖muC d‖ ≤ 1 := by
  simpa [muC] using (show |(moebius d:ℝ)| ≤ 1 by exact_mod_cast
    (show |moebius d| ≤ 1 from abs_moebius_le_one))

theorem mu_sum (n : ℕ) : ∑ d ∈ n.divisors, muC d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℂ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply,muC] using h

theorem rough_divisors (y : ℝ) {n : ℕ} (hn : 0 < n) :
    n.divisors.filter (fun d => smooth y d = 1) = (rough y n).divisors := by
  ext d
  have hr := (parts_pos y hn).2
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,h⟩
    have hp := Nat.pos_of_dvd_of_pos hd hn
    have he := rough_mul y hp (Nat.div_pos (Nat.le_of_dvd hn hd) hp)
    rw [Nat.mul_div_cancel' hd,rough_of_large hp h] at he
    exact ⟨⟨_,he⟩,hr.ne'⟩
  · rintro ⟨h,_⟩
    have hp := Nat.pos_of_dvd_of_pos h hr
    have e := smooth_mul_eq_one (y:=y) hp (Nat.div_pos (Nat.le_of_dvd hr h) hp)
    rw [Nat.mul_div_cancel' h] at e
    exact ⟨⟨dvd_trans h ⟨_,(parts_mul y hn).symm.trans (mul_comm _ _)⟩,hn.ne'⟩,
      (e.mp (smooth_rough y hn)).1⟩

def smoothTest (y : ℝ) (n : ℕ) : ℂ := if smooth y n = n then 1 else 0

theorem smooth_convolution (y : ℝ) : Convolves (roughMu y) (fun _ => 1) (smoothTest y) := by
  intro n hn
  have h : smooth y n = n ↔ rough y n = 1 :=
    ⟨rough_of_small hn,fun e => by simpa [e] using parts_mul y hn⟩
  simp only [roughMu,mul_one,← sum_filter,rough_divisors y hn,mu_sum,smoothTest,h]

theorem smooth_mean (t y : ℝ) {x : ℝ} (hx : 0 < x) :
    tmean t x (smoothTest y) =
      ∑ d ∈ largeParts y ⌊x⌋₊, (muC d / d) * arch t d * tmean t (x/d) (fun _ => 1) := by
  rw [tmean_convolution t hx (smooth_convolution y),largeParts,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : smooth y d = 1 <;> simp [roughMu,h]

theorem smooth_size (t x y : ℝ) (hx : 0 < x) :
    ‖tmean t x (smoothTest y)‖ ≤ ((smallParts y ⌊x⌋₊).card:ℝ)/x := by
  simp only [tmean,smoothTest,ite_mul,one_mul,zero_mul,← sum_filter,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx,smallParts]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) hx.le
  exact (sum_le_card_nsmul _ _ 1 (fun n hn =>
    ((arch_phase t).2 n (mem_Ioc.mp (mem_filter.mp hn).1).1).le)).trans_eq (by simp)

end
end AffineElliott
end
