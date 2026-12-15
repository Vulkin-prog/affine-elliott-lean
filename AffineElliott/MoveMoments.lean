module

public import AffineElliott.PairForms

/-! # Quantitative stability of the finite moment inequalities -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {v t u : Fin k → ℝ} {X Y K D : ℝ}

theorem Resonance.later (h : Resonance v t X K) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hY : X ≤ Y) : Resonance v t Y K :=
  fun l => (h l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hY _) hK)

/-- Perturbing the heights by a fixed bounded vector only changes the constant. -/
theorem Resonance.adjust (h : Resonance v t X K) (hx : 1 ≤ X) (hD : 0 ≤ D)
    (he : ∀ i, |u i - t i| ≤ D) : Resonance v u X (K + momentWeight v * D) := by
  intro l
  have hh : |moment v u l - moment v t l| ≤ momentWeight v * D := by
    rw [moment,moment,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ i, |v i ^ l.val| * D) (sum_le_sum fun i _ => ?_) ?_
    · rw [← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f:=fun l : Fin k => ∑ i, |v i ^ l.val|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ l)) hD
  rw [add_mul,add_comm]
  have h₀ : 0 ≤ momentWeight v := by unfold momentWeight; positivity
  calc
    _ = |(moment v u l - moment v t l) + moment v t l| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add
      (hh.trans (le_mul_of_one_le_right (mul_nonneg h₀ hD) (one_le_pow₀ hx))) (h l))

def translationCost (k : ℕ) (c : ℝ) := shiftRadius (fun l : Fin k =>
  ∑ i ∈ range (l.val+1), |c^(l.val-i) * (l.val.choose i:ℝ)|)

theorem translationCost_ge (k : ℕ) (c : ℝ) : 1 ≤ translationCost k c := shiftRadius_ge _

/-- Binomial translation of all moments, including degree zero. -/
theorem Resonance.translate (h : Resonance v t X K) (hx : 1 ≤ X) (hK : 0 ≤ K) (c : ℝ) :
    Resonance (fun j => v j+c) t X (translationCost k c * K) := by
  intro l
  let f (i : ℕ) := c^(l.val-i) * (l.val.choose i:ℝ)
  have he : moment (fun j => v j + c) t l =
      ∑ i ∈ range (l.val+1), f i * ∑ j, v j^i*t j := by
    simp only [moment,add_pow,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold f;ring
  rw [he,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:=∑ i ∈ range (l.val+1), |f i| * (K*X^l.val)) (sum_le_sum ?_) ?_
  · intro i hi
    have hi' := mem_range.mp hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((h ⟨i,by omega⟩).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (show i ≤ l.val by omega)) hK)) (abs_nonneg _)
  rw [← sum_mul]
  have hx' := zero_le_one.trans hx
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (shiftRadius_bound
    (fun l : Fin k => ∑ i ∈ range (l.val+1), |c^(l.val-i) * (l.val.choose i:ℝ)|) l)) (by positivity)

end
end AffineElliott
end
