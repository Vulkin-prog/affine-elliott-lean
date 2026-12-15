module

public import AffineElliott.LowDrift

/-! # Restricting a twisted mean to units modulo a small integer -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {b : ℕ} {x X y V t z : ℝ} {f w : ℕ → ℂ}

def unitsOnly (b : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ := if n.Coprime b then w n else 0

def maskCoeff (b : ℕ) (f : ℕ → ℂ) (d : ℕ) : ℂ := if d ∣ b then muC d * f d else 0

theorem mask_convolution (b : ℕ) (hw : ∀ d, d ∣ b → 0 < d →
    ∀ m, 0 < m → w (d*m) = f d * w m) :
    Convolves (maskCoeff b f) w (unitsOnly b w) := by
  intro n hn
  have e : n.divisors.filter (fun d => d ∣ b) = (n.gcd b).divisors := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hn.ne',(Nat.gcd_pos_of_pos_left b hn).ne']
  simp only [unitsOnly,Nat.Coprime]
  conv => lhs; rw [← one_mul (w n),← zero_mul (w n),← ite_mul,← mu_sum,← e,sum_mul,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.pos_of_mem_divisors hd
  have hr := (Nat.mem_divisors.mp hd).1
  have h' := Nat.div_pos (Nat.le_of_dvd hn hr) h
  by_cases he : d ∣ b
  · have hs := hw d he h _ h'
    rw [Nat.mul_div_cancel' hr] at hs
    simp only [maskCoeff,he,ite_true,mul_assoc,← hs]
  simp [maskCoeff,he]

theorem mask_bound {ε : ℝ} (hb : 0 < b) (hx : 0 < x) (hε : 0 ≤ ε)
    (hf : ∀ d, 0 < d → ‖f d‖ ≤ 1)
    (hw : ∀ d, d ∣ b → 0 < d → ∀ m, 0 < m → w (d*m) = f d * w m)
    (ht : ∀ d : ℕ, 0 < d → d ≤ b → ‖tmean t (x/d) w‖ ≤ ε) :
    ‖tmean t x (unitsOnly b w)‖ ≤ (1+log b)*ε := by
  rw [tmean_convolution t hx (mask_convolution b hw)]
  apply (norm_sum_le _ _).trans
  change ∑ d ∈ Ioc 0 ⌊x⌋₊, ‖outerTerm (maskCoeff b f) w t x d‖ ≤ _
  let S := (Ioc 0 ⌊x⌋₊).filter fun d => d ≤ b
  calc
    _ ≤ ∑ d ∈ S, 1/(d:ℝ)*ε := by
      unfold S
      rw [sum_filter]
      refine sum_le_sum fun d hd => ?_
      have h := (mem_Ioc.mp hd).1
      rw [outer_norm _ _ _ _ h]
      by_cases he : d ∣ b
      · have e := Nat.le_of_dvd hb he
        rw [ite_eq_left e,maskCoeff,ite_eq_left he,norm_mul]
        exact mul_le_mul (div_le_div_of_nonneg_right
          ((mul_le_of_le_one_right (norm_nonneg _) (hf d h)).trans (mu_norm _))
          (by positivity)) (ht d h e) (norm_nonneg _) (by positivity)
      simp only [maskCoeff,ite_eq_right he,norm_zero,zero_div,zero_mul]
      split <;> positivity
    _ ≤ (∑ d ∈ Ioc 0 b, 1/(d:ℝ)) * ε := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
        (fun _ _ _ => by positivity)) hε
      intro d hd
      obtain ⟨a,e⟩ := mem_filter.mp hd
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp a).1,e⟩
    _ ≤ _ := by rw [harmonic_prefix]; exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log _) hε

theorem mask_drift (hb : 0 < b) (hv : 2 ≤ V) (hb' : 1+log b ≤ V)
    (hx : 0 < x) (he : |log x-log X| ≤ V^60/4) (hy : 1 ≤ y)
    (ht : (3+|t| * log x)*log y ≤ exp (V^60))
    (hf : Phase f) (hw : ∀ d, d ∣ b → 0 < d → ∀ m, 0 < m → w (d*m) = f d * w m)
    (h : ∀ u, 0 < u → |log u-log X| ≤ V^60/2 → (3+|t| * log u)*log y ≤ exp (V^60) →
      ‖tmean t u w‖ ≤ 86000/V^19) :
    ‖tmean t x (unitsOnly b w)‖ ≤ 86000/V^18 := by
  have hv₀ : 0 < V := by linarith
  refine (mask_bound hb hx (show 0 ≤ 86000/V^19 by positivity) hf.1.2.1 hw ?_).trans ?_
  · intro d hd hd'
    have hp : (0:ℝ) < d := by positivity
    refine h _ (by positivity) ?_ ?_
    · have h₁ := log_le_log hp (Nat.cast_le.mpr hd')
      have h₂ : 0 ≤ log d := log_nonneg (by exact_mod_cast hd)
      have h₃ : 4*V ≤ V^60 := by
        have hv₁ : 1 ≤ V := by linarith
        refine le_trans ?_ (pow_le_pow_right₀ hv₁ (show 3 ≤ 60 by decide))
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (by nlinarith) hv₀.le
      rw [log_div hx.ne' hp.ne',abs_le]
      rw [abs_le] at he
      constructor <;> linarith
    · have hy' := log_nonneg hy
      apply le_trans _ ht
      gcongr
      exact div_le_self hx.le (by exact_mod_cast hd)
  exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans_eq (by field_simp)

end
end AffineElliott
end
