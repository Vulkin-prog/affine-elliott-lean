module

public import AffineElliott.WeylWeight

/-! # Removing a major-arc leading term with a periodic and a Lipschitz factor -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {d q : ℕ} {p : Polynomial ℝ} {X L γ : ℝ} {I : Finset ℕ}

theorem polyStep_top (hp : p.natDegree ≤ d+1) (h : ℝ) :
    (polyStep h p).coeff d = (↑(d+1):ℝ) * p.coeff (d+1) * h := by
  have hh : (Polynomial.hasseDeriv d p).natDegree < 2 :=
    (Polynomial.natDegree_hasseDeriv_le p d).trans_lt (by omega)
  rw [polyStep, Polynomial.coeff_sub, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range' hh]
  simp only [sum_range_succ,sum_range_zero,zero_add,Polynomial.hasseDeriv_coeff,
    Nat.choose_self,Nat.cast_one,one_mul,pow_zero,pow_one,mul_one,add_comm 1 d,
    Nat.choose_succ_self_right]
  ring

theorem polyStep_linear (hp : p.natDegree ≤ 1) (h x : ℝ) :
    p.eval (x+h) = p.eval x + h*p.coeff 1 := by
  simp only [Polynomial.eval_eq_sum_range' (show p.natDegree < 2 by omega),
    sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one]
  ring

def dropPower (d : ℕ) (p : Polynomial ℝ) := p - Polynomial.monomial d (p.coeff d)

theorem dropPower_degree (hp : p.natDegree ≤ d+1) :
    (dropPower (d+1) p).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [dropPower,Polynomial.coeff_sub,Polynomial.coeff_monomial_apply]
  split
  · subst i; rw [sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),sub_zero]

theorem dropPower_coeff (p : Polynomial ℝ) {i : ℕ} (hi : i < d) :
    (dropPower d p).coeff i = p.coeff i := by
  rw [dropPower,Polynomial.coeff_sub,Polynomial.coeff_monomial_of_ne _ hi.ne,sub_zero]

def powerTwist (d : ℕ) (γ : ℝ) (n : ℕ) := turn (γ*(n:ℝ)^d)

theorem dropPower_twist (p : Polynomial ℝ) (u : ℕ → ℂ) (d : ℕ) :
    polyTwist (fun n => u n * powerTwist d (p.coeff d) n) (dropPower d p) = polyTwist u p := by
  funext n
  rw [polyTwist,polyTwist,powerTwist,dropPower,Polynomial.eval_sub,Polynomial.eval_monomial,
    mul_assoc,← turn_add,add_sub_cancel]

theorem rational_period (d : ℕ) (hq : 0 < q) (z : ℤ) :
    Weight q (powerTwist d ((z:ℝ)/q)) := by
  refine ⟨fun n => ?_, fun n => (turn_norm _).le⟩
  obtain ⟨m,hm⟩ := ((show n ≡ n+q [MOD q] by simp [Nat.ModEq]).pow d).dvd
  have he : ((↑(n+q:ℕ):ℝ))^d - (n:ℝ)^d = q*(m:ℝ) := by exact_mod_cast hm
  have h : (z:ℝ)/q*((↑(n+q:ℕ):ℝ))^d = (z:ℝ)/q*(n:ℝ)^d + ↑(z*m) := by
    rw [Int.cast_mul]
    field_simp
    linarith only [congrArg (fun x : ℝ => x * z) he]
  rw [powerTwist,powerTwist,h,turn_add,turn_int,mul_one]

def powerCost (d : ℕ) (L : ℝ) := 2*Real.pi*L*(d+1)*2^d

theorem slow_power (hi : InScale X I) (hx : 0 < X) (hγ : |γ| ≤ L/X^(d+1)) :
    SlowOn I X (powerCost d L) (powerTwist (d+1) γ) := by
  refine ⟨fun _ => (turn_norm _).le,?_⟩
  intro n hn m hm h
  apply (turn_diff _ _).trans
  rw [← mul_sub,abs_mul]
  have he : |(m:ℝ)^(d+1) - (n:ℝ)^(d+1)| ≤
      ((m:ℝ)-n)*(↑(d+1):ℝ)*(2*X)^d := by
    have h' := abs_pow_sub_pow_le (m:ℝ) (n:ℝ) (d+1)
    rw [Nat.add_sub_cancel,Nat.abs_cast,Nat.abs_cast,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr h)),max_eq_left (Nat.cast_le.mpr h)] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m)
      (hi.2 m hm).2 _) (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (by positivity)))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hγ he (abs_nonneg _) ((abs_nonneg _).trans hγ))
    (by positivity : 0 ≤ 2*Real.pi)).trans_eq
  rw [powerCost,pow_succ X,mul_pow]
  push_cast
  field_simp

theorem weyl_power (hi : InScale X I) (hx : 0 < X) (hq : 0 < q)
    (he : intGap (q*γ) ≤ L/X^(d+1)) :
    WeylWeight I X q (powerCost d L) (powerTwist (d+1) γ) := by
  let z := round (q*γ)
  let r := (z:ℝ)/q
  have hh : |γ-r| ≤ L/X^(d+1) := by
    rw [show γ-r = ((q:ℝ)*γ-z)/q by unfold r; field_simp,abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans he
  refine ⟨_,_,rational_period (d+1) hq z,slow_power hi hx hh,?_⟩
  funext n
  change turn _ = turn (r*(n:ℝ)^(d+1)) * turn _
  rw [← turn_add,← add_mul,add_sub_cancel]

end
end AffineElliott
end
