module

public import AffineElliott.TrialExpansion
public import AffineElliott.Prediction

/-! # Negligible reference excess for any finite query design using public information -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X : ℕ → ℝ} {r : ℕ → ℕ → ℂ} {P H : ℕ} {τ : ℝ} {L : Type*}
  [Fintype L] [DecidableEq L]

theorem reference_expand (H : ℕ) (τ : ℝ) (A : ℕ → Finset ℕ)
    (B : ℕ → ℕ → Finset L) (a : ℕ → ℕ → ℂ) (S : ℕ → ℂ) :
    reference H τ A B a S = ∑ σ, inkWeight 0 (fun _ : L => 0) σ *
      (trial H S (fun i => capScore τ (signRow (A i) (B i) (a i) σ)) - 1) := by
  simp only [reference,mul_sub,mul_one,sum_sub_distrib,inkWeight_sum]

/-- A fixed number of cuts is enough. Only the active list and
its bounded coefficients need to respect the public partition. -/
theorem public_reference (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hP : 0 < P) (hτ : 0 ≤ τ)
    (T M : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ M)
    (A : ℕ → ℕ → ℕ → Finset ℕ) (B : ℕ → ℕ → Finset L) (a : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hfree : ∀ l x y, sameSlice P (D l) x y → ∀ i ∈ range H,
      A l x i = A l y i ∧ ∀ d ∈ A l x i, a l x i d = a l y i d) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
      reference H τ (A l x) B (a l x) (fun i => r l (x+i))) := by
  let K := fun (σ : L → Fin 4) l x i => capScore τ (signRow (A l x i) (B i) (a l x i) σ)
  have hh (σ : L → Fin 4) (l x y : ℕ) (he : sameSlice P (D l) x y)
      (i : ℕ) (hi : i ∈ range H) : K σ l x i = K σ l y i := by
    obtain ⟨hA,ha⟩ := hfree l x y he i hi
    unfold K signRow
    refine congrArg _ (sum_congr hA (fun d hd => ?_))
    rw [ha d (by rwa [hA])]
  simp_rw [reference_expand,sum_comm (s:=Ioc 0 _),← mul_sum]
  refine negligible_sum hX _ (fun σ l => inkWeight 0 (fun _ : L => 0) σ *
    ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊), (trial H (fun i => r l (x+i)) (K σ l x) - 1))
    (fun σ _ => ?_)
  exact negligible_mul _ (trial_average hX hr hm hP T M D hD (K σ)
    (fun _ _ _ _ => (capScore_norm hτ _).trans (by norm_num)) (hh σ)) hX

end
end AffineElliott
end
