module

public import AffineElliott.Cofactors
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Chebyshev

/-! # Finite divisor convolutions and rough harmonic mass -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {N : ℕ} {y : ℝ}

/-- Finite Dirichlet convolution summed on a prefix. -/
theorem hyperbola {E : Type*} [AddCommMonoid E] (N : ℕ) (F : ℕ → ℕ → E) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, F d (n/d) =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/d), F d m := by
  rw [sum_sigma',sum_sigma']
  symm
  refine sum_bij (fun a _ => ⟨a.1*a.2,a.1⟩) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hd,hm⟩ := mem_sigma.mp ha
    obtain ⟨h,_⟩ := mem_Ioc.mp hd
    obtain ⟨l,r⟩ := mem_Ioc.mp hm
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h l, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp r⟩,Nat.mem_divisors.mpr
        ⟨dvd_mul_right _ _,(Nat.mul_pos h l).ne'⟩⟩
  · rintro ⟨a,u⟩ ha ⟨b,v⟩ _ h
    have h₀ := (mem_Ioc.mp (mem_sigma.mp ha).1).1
    have h₁ := congrArg Sigma.fst h
    have h₂ := congrArg (fun i : Σ _ : ℕ, ℕ => i.snd) h
    change 0 < a at h₀
    change a*u = b*v at h₁
    change a = b at h₂
    subst b
    rw [Nat.eq_of_mul_eq_mul_left h₀ h₁]
  · rintro ⟨n,d⟩ hn
    obtain ⟨e,g⟩ := mem_sigma.mp hn
    obtain ⟨h,l⟩ := mem_Ioc.mp e
    have hd := Nat.pos_of_mem_divisors g
    have hdvd := (Nat.mem_divisors.mp g).1
    have he := Nat.le_of_dvd h hdvd
    refine ⟨⟨d,n/d⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,he.trans l⟩,
      mem_Ioc.mpr ⟨Nat.div_pos he hd,Nat.div_le_div_right l⟩⟩,?_⟩
    simp [Nat.mul_div_cancel' hdvd]
  · intro a ha
    have h := (mem_Ioc.mp (mem_sigma.mp ha).1).1
    simp only [Nat.mul_div_cancel_left _ h]

theorem harmonic_prefix (N : ℕ) : ∑ n ∈ Ioc 0 N, 1 / (n:ℝ) = harmonic N := by
  rw [show Ioc 0 N = Icc 1 N by ext n; simp; omega]
  simp [harmonic_eq_sum_Icc]

theorem large_harmonic_aux (y : ℝ) (N : ℕ) :
    (∑ d ∈ largeParts y N, 1 / (d:ℝ)) * (harmonic ⌊y⌋₊ : ℝ) ≤ harmonic (N*⌊y⌋₊) := by
  let M := N*⌊y⌋₊
  have h (d : ℕ) (hd : d ∈ largeParts y N) :
      Ioc 0 ⌊y⌋₊ ⊆ smallParts y (M/d) := by
    obtain ⟨⟨e,l⟩,_⟩ := mem_large.mp hd
    intro n hn
    obtain ⟨r,s⟩ := mem_Ioc.mp hn
    refine mem_small.mpr ⟨⟨r,(Nat.le_div_iff_mul_le e).mpr ?_⟩,smooth_of_le r ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul l s
    · exact (Nat.le_floor_iff (Nat.floor_pos.mp (r.trans_le s) |>.trans' zero_le_one)).mp s
  have hmass := cofactor_sum y M (fun d m => 1 / ((d:ℝ)*m))
  simp only [← Nat.cast_mul,mul_comm (rough y _) (smooth y _)] at hmass
  have e : ∑ n ∈ Ioc 0 M, 1 / ((smooth y n * rough y n : ℕ):ℝ) = harmonic M :=
    (sum_congr rfl fun n hn => by rw [parts_mul y (mem_Ioc.mp hn).1]).trans (harmonic_prefix M)
  rw [e] at hmass
  rw [hmass,← harmonic_prefix,sum_mul]
  by_cases hy : 1 ≤ ⌊y⌋₊
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show largeParts y N ⊆ largeParts y M from fun d hd => mem_large.mpr
      ⟨⟨(mem_large.mp hd).1.1,(mem_large.mp hd).1.2.trans (Nat.le_mul_of_pos_right N hy)⟩,
        (mem_large.mp hd).2⟩) (fun d _ _ => by positivity))
    refine sum_le_sum fun d hd => ?_
    rw [mul_sum]
    simp only [Nat.cast_mul,one_div,mul_inv_rev,mul_comm (d:ℝ)⁻¹]
    exact sum_le_sum_of_subset_of_nonneg (h d hd) (fun _ _ _ => by positivity)
  · simp [show ⌊y⌋₊ = 0 by omega,M,largeParts]

/-- Every rough d pairs injectively with each m ≤ y. No Euler product is needed. -/
theorem large_harmonic (hy : 1 ≤ y) (hN : y ≤ N) (hl : 1 ≤ log y) :
    (∑ d ∈ largeParts y N, 1 / (d:ℝ)) * log y ≤ 3 * log N := by
  have hk : (0:ℝ) < N := zero_lt_one.trans_le (hy.trans hN)
  have hq : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hy
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_harmonic_floor y (by linarith)) (by positivity)
    _ ≤ _ := large_harmonic_aux y N
    _ ≤ _ := harmonic_le_one_add_log _
    _ ≤ _ := by
      rw [Nat.cast_mul,log_mul hk.ne' hq.ne']
      linarith [log_le_log hq (Nat.floor_le (zero_le_one.trans hy)),
        log_le_log (zero_lt_one.trans_le hy) hN]

end
end AffineElliott
end
