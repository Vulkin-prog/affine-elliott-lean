module

public import AffineElliott.InkPairs

/-! # First and second moments for a row of disjoint letter queries -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {P : Type*}

/-- Each active d is a query of a set of positions. -/
def readRow (A : Finset ℕ) (B : ℕ → Finset P) (a : ℕ → ℂ) (f : P → ℂ) :=
  ∑ d ∈ A, a d * ∏ p ∈ B d, f p

/-- Evaluate the queries in the reference alphabet. -/
def signRow (A : Finset ℕ) (B : ℕ → Finset P) (a : ℕ → ℂ) (σ : P → Fin 4) :=
  ∑ d ∈ A, a d * inkRead (B d) σ

variable [Fintype P] [DecidableEq P] {s : ℕ} {A : Finset ℕ} {B : ℕ → Finset P}
    {a : ℕ → ℂ} {ρ V : ℝ} {f : P → ℂ}

theorem signRow_mean (ρ : ℝ) (f : P → ℂ) (a : ℕ → ℂ)
    (hB : ∀ d ∈ A, #(B d) = s) :
    ∑ σ, (inkWeight ρ f σ:ℂ) * signRow A B a σ = (ρ:ℂ)^s * readRow A B a f := by
  unfold signRow readRow
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun d hd => ?_)
  calc
    _ = a d * ∑ σ, (inkWeight ρ f σ:ℂ) * inkRead (B d) σ := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by rw [ink_read_average,hB d hd]; ring

theorem signRow_mean_re (ρ : ℝ) (f : P → ℂ) (a : ℕ → ℂ)
    (hB : ∀ d ∈ A, #(B d) = s) (z : ℂ) :
    ∑ σ, inkWeight ρ f σ * (z * signRow A B a σ).re = ρ^s * (z * readRow A B a f).re := by
  simp_rw [← Complex.re_ofReal_mul,← Complex.re_sum]
  have he : ∀ σ, (inkWeight ρ f σ:ℂ) * (z * signRow A B a σ) =
      z * ((inkWeight ρ f σ:ℂ) * signRow A B a σ) := fun _ => mul_left_comm _ _ _
  simp_rw [he,← mul_sum,signRow_mean ρ f a hB]
  rw [mul_left_comm,← Complex.ofReal_pow,Complex.re_ofReal_mul]

theorem signRow_energy (hρ : 0 ≤ ρ) (hf : ∀ p, ‖f p‖ ≤ 1)
    (ha : ∀ d ∈ A, ‖a d‖ ≤ 1) (hB : ∀ d ∈ A, #(B d) = s)
    (hd : ∀ d ∈ A, ∀ e ∈ A, d ≠ e → Disjoint (B d) (B e))
    (hV : (#A:ℝ) ≤ V) :
    ∑ σ, inkWeight ρ f σ * ‖signRow A B a σ‖^2 ≤ (1 + (ρ^s)^2 * V) * #A := by
  unfold signRow
  rw [weighted_sq_expansion (inkWeight ρ f) A a (fun d => inkRead (B d)),mul_comm _ (#A:ℝ),
    ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun d hda => ?_)
  calc
    _ ≤ ∑ e ∈ A, ((if d = e then 1 else 0) + (ρ^s)^2) := by
      refine sum_le_sum (fun e hea => ?_)
      have hc : ‖a d * conj (a e)‖ ≤ 1 := by
        rw [norm_mul,RCLike.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha d hda)).trans (ha e hea)
      apply (Complex.re_le_norm _).trans
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
      by_cases he : d = e
      · subst e
        rw [ite_eq_left rfl,ink_diagonal,norm_one]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [ite_eq_right he,zero_add,pow_two,← hB d hda]
        have ht := ink_read_pair hρ hf (hd d hda e hea he)
        rwa [hB e hea,← hB d hda] at ht
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => 1) hda,sum_const,nsmul_eq_mul,
        mul_comm (#A:ℝ)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (sq_nonneg _))

end
end AffineElliott
end
