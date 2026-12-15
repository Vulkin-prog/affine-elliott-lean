module

public import AffineElliott.Likelihood
public import AffineElliott.InkRows

/-! # A finite prediction inequality for complex data with overlapping queries -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {P : Type*} [Fintype P] [DecidableEq P]
    {ρ τ V : ℝ} {H s : ℕ}
    {A : ℕ → Finset ℕ} {B : ℕ → ℕ → Finset P} {a : ℕ → ℕ → ℂ}
    {f : P → ℂ} {S : ℕ → ℂ}

/-- Reference excess. Only the coefficients and the list of queried
positions enter the reference predictor. The letters do not enter. -/
def reference (H : ℕ) (τ : ℝ) (A : ℕ → Finset ℕ) (B : ℕ → ℕ → Finset P)
    (a : ℕ → ℕ → ℂ) (S : ℕ → ℂ) :=
  (∑ σ, inkWeight 0 (fun _ : P => 0) σ *
    trial H S (fun i => capScore τ (signRow (A i) (B i) (a i) σ))) - 1

theorem prediction_mean (ρ τ : ℝ) (f : P → ℂ) (S : ℕ → ℂ)
    (a : ℕ → ℕ → ℂ) (hB : ∀ i ∈ range H, ∀ d ∈ A i, #(B i d) = s) :
    (∑ σ, inkWeight ρ f σ * (τ * ∑ i ∈ range H, (S i * signRow (A i) (B i) (a i) σ).re)) =
    τ * ρ^s * ∑ i ∈ range H, (S i * readRow (A i) (B i) (a i) f).re := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  simp_rw [mul_left_comm (inkWeight ρ f _) τ]
  rw [← mul_sum,signRow_mean_re ρ f (a i) (hB i hi),mul_assoc]

theorem prediction_energy (hρ : 0 ≤ ρ) (τ : ℝ) (hf : ∀ p, ‖f p‖ ≤ 1)
    (ha : ∀ i ∈ range H, ∀ d ∈ A i, ‖a i d‖ ≤ 1)
    (hB : ∀ i ∈ range H, ∀ d ∈ A i, #(B i d) = s)
    (hd : ∀ i ∈ range H, ∀ d ∈ A i, ∀ e ∈ A i, d ≠ e → Disjoint (B i d) (B i e))
    (hV : ∀ i ∈ range H, (#(A i):ℝ) ≤ V) :
    (∑ σ, inkWeight ρ f σ * (2*τ^2 * ∑ i ∈ range H, ‖signRow (A i) (B i) (a i) σ‖^2)) ≤
    2 * τ^2 * (1+(ρ^s)^2*V) * (∑ i ∈ range H, (#(A i):ℝ)) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum (fun i hi => ?_)
  simp_rw [mul_left_comm (inkWeight ρ f _) (2*τ^2)]
  rw [← mul_sum,mul_assoc (2*τ^2)]
  exact mul_le_mul_of_nonneg_left
    (signRow_energy hρ hf (ha i hi) (hB i hi) (hd i hi) (hV i hi)) (by positivity)

/-- Finite prediction bound. Positions may repeat across rows. Within
one row the active queries must be pairwise disjoint and have length s.
This works for disk-valued observations and letters, including s = 0. -/
theorem prediction (hρ : 0 ≤ ρ) (hu : ρ ≤ 1/4) (hτ : 0 ≤ τ)
    (hf : ∀ p, ‖f p‖ ≤ 1) (hs : ∀ i ∈ range H, ‖S i‖ ≤ 1)
    (ha : ∀ i ∈ range H, ∀ d ∈ A i, ‖a i d‖ ≤ 1)
    (hB : ∀ i ∈ range H, ∀ d ∈ A i, #(B i d) = s)
    (hd : ∀ i ∈ range H, ∀ d ∈ A i, ∀ e ∈ A i, d ≠ e → Disjoint (B i d) (B i e))
    (hV : ∀ i ∈ range H, (#(A i):ℝ) ≤ V) :
    τ * ρ^s * (∑ i ∈ range H, (S i * readRow (A i) (B i) (a i) f).re) ≤
    2 * τ^2 * (1+(ρ^s)^2*V) * (∑ i ∈ range H, (#(A i):ℝ)) +
    2*ρ * (∑ p, ‖f p‖) + reference H τ A B a S := by
  let T := fun σ i => signRow (A i) (B i) (a i) σ
  have hp (σ) : 0 < trial H S (fun i => capScore τ (T σ i)) :=
    prod_pos fun i hi => capScore_pos hτ (hs i hi) _
  have h := likelihood_sum (inkWeight ρ f) (inkWeight 0 f)
    (fun σ => trial H S (fun i => capScore τ (T σ i)))
    (fun σ => τ * ∑ i ∈ range H, (S i * T σ i).re)
    (fun σ => 2 * τ^2 * ∑ i ∈ range H, ‖T σ i‖^2)
    (inkWeight_pos hρ hu hf) (inkWeight_pos le_rfl (by norm_num) hf) hp
    (inkWeight_sum ρ f) (fun σ => trial_bound H hτ hs (T σ)) (inkWeight_cost hρ hu hf)
  unfold T at h
  rw [prediction_mean ρ τ f S a hB,inkWeight_zero f,add_sub_assoc] at h
  exact h.trans (add_le_add (add_le_add (prediction_energy hρ τ hf ha hB hd hV) le_rfl) le_rfl)

end
end AffineElliott
end
