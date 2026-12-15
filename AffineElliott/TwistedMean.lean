module

public import AffineElliott.TwistKernel
public import AffineElliott.BandCost

/-! # Exact twisted means and finite convolutions at real cutoffs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {x y : ℝ} {f g h : ℕ → ℂ}

/-- One-variable mean with an arbitrary real endpoint, using n^it. -/
def tmean (t x : ℝ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Ioc 0 ⌊x⌋₊, f n * arch t n) / x

theorem tmean_zero (x : ℝ) (f : ℕ → ℂ) :
    tmean 0 x f = (∑ n ∈ Ioc 0 ⌊x⌋₊, f n) / x := by simp [tmean,arch]

theorem tmean_bound (t : ℝ) (hx : 0 < x) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) :
    ‖tmean t x f‖ ≤ 1 := by
  rw [tmean,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx,one_mul]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 1 ?_).trans
  · simpa using Nat.floor_le hx.le
  intro n hn
  have h := (mem_Ioc.mp hn).1
  rw [norm_mul,(arch_phase _).2 _ h,mul_one]
  exact hf _ h

theorem tmean_congr (t x : ℝ) (h : ∀ n, 0 < n → f n = g n) :
    tmean t x f = tmean t x g := by
  unfold tmean
  congr 1
  exact sum_congr rfl fun n hn => by rw [h n (mem_Ioc.mp hn).1]

theorem tmean_sub (t x : ℝ) (z : ℂ) (f g : ℕ → ℂ) :
    tmean t x (fun n => f n - z*g n) = tmean t x f - z*tmean t x g := by
  simp only [tmean,sub_mul,sum_sub_distrib,sub_div,mul_assoc,← mul_sum,mul_div_assoc]

theorem tmean_one (t : ℝ) (hx : 1 ≤ x) :
    ‖tmean t x (fun _ => 1) - waveAverage t x‖ ≤ (3+|t| * log x)/x := by
  have h := zero_lt_one.trans_le hx
  have he : (x:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [tmean,one_mul]
  rw [div_sub' he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact div_le_div_of_nonneg_right (power_sum t hx) h.le

/-- An identity on positive integers suffices for all normalized sums. -/
def Convolves (g h f : ℕ → ℂ) : Prop :=
  ∀ n, 0 < n → f n = ∑ d ∈ n.divisors, g d * h (n/d)

theorem tmean_convolution (t : ℝ) (hx : 0 < x) (e : Convolves g h f) :
    tmean t x f =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, (g d / d) * arch t d * tmean t (x/d) h := by
  let F := fun d n : ℕ => g d * arch t d * (h n * arch t n)
  have he : ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * arch t n =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, ∑ d ∈ n.divisors, F d (n/d) := by
    refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_Ioc.mp hn).1
    rw [e n hn',sum_mul]
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.pos_of_mem_divisors hd
    have dd := (Nat.mem_divisors.mp hd).1
    have ha := (arch_phase t).1.2.2 _ _ hd' (Nat.div_pos (Nat.le_of_dvd hn' dd) hd')
    rw [Nat.mul_div_cancel' dd] at ha
    rw [ha]
    unfold F
    ring
  rw [tmean,he,hyperbola,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_Ioc.mp hd).1
  have hz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  rw [tmean,Nat.floor_div_natCast,Complex.ofReal_div,Complex.ofReal_natCast]
  unfold F
  rw [← mul_sum]
  field_simp

theorem marked_tmean (t : ℝ) (hx : 0 < x) (y : ℝ) (f B : ℕ → ℂ) :
    tmean t x (marked y f B) =
      ∑ d ∈ largeParts y ⌊x⌋₊, (B d / d) * arch t d *
      tmean t (x/d) (fun n => if smooth y n = n then f n else 0) := by
  rw [tmean,group_marked _ _ _ _ _ (arch_phase t).1.2.2,sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (mem_large.mp hd).1.1
  have hz : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw : (d:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  simp only [tmean,Nat.floor_div_natCast,Complex.ofReal_div,Complex.ofReal_natCast,
    ite_mul,zero_mul,← sum_filter,smallParts]
  field_simp

end
end AffineElliott
end
