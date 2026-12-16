module

public import AffineElliott.LinearProjected
public import Chowla.Bipartition.Projected

/-! # The cost of selecting a common denominator and automorphism -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Lift Chowla.Lift.Poly Chowla.PrimeTwist.Spectrum Chowla.MarkedGraph
open Chowla.Terminal Chowla.Bipartition Module
variable {p r : ℝ} {m d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

def paletteLoss (m : ℕ) := ((3*(m*m)+3:ℕ):ℝ)
theorem palette_min (m : ℕ) : 2 ≤ paletteLoss m := by
  unfold paletteLoss; norm_cast; omega

variable {α ι : Type*} [Fintype α] [Fintype ι] {E : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q H : ℝ} {B : Bracket ι}
    {v : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ι → ℝ}
    {w : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ℝ}

theorem palette_select (e : Basis (Fin m) ℚ L)
    (hp : 1 ≤ p)
    (h6 : 6 ≤ exp p) (hrev : reverseCost d 1 ≤ exp p) (hr : paletteLoss m*p ≤ r)
    (hg : Graph E z f U X h Q (1/exp p)) (hU : 0 < U.card) (hh : 0 < H)
    (hedge : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ φ b, (φ,b) ∈ palette e p ∧
      DirectedEdge B d b (v φ) (w φ) (fun i => position h (z i)) Q H (exp p) i l r s) :
    ∃ φ b, (φ,b) ∈ palette e p ∧ ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (1/exp r) ∧
      Raw B d b D (fun i => position h (z i))
        (fun i => v φ (σ i) i) (fun i => w φ (σ i) i) Q H (exp r) := by
  let T := exp r / exp p
  have hp₀ := zero_le_one.trans hp
  have h₁ : 2*p ≤ r := (mul_le_mul_of_nonneg_right (palette_min m) hp₀).trans hr
  have ht := exp_le_exp.mpr (show p ≤ r by linarith)
  have hrev' : reverseCost d (exp p) ≤ exp r := by
    have hu := mul_le_mul_of_nonneg_right hrev (exp_pos p).le
    apply le_trans (b := exp p ^ 2) (by unfold reverseCost at *; linarith)
    rw [sq,← exp_add,exp_le_exp]; linarith
  have hc : 2*((palette e p).card:ℝ) ≤ T :=
    (le_div_iff₀ (exp_pos _)).mpr (by
      apply (mul_le_mul_of_nonneg_right (palette_cost e h6 le_rfl) (exp_pos p).le).trans
      rw [←pow_succ,←exp_natCast_mul,exp_le_exp]
      exact hr)
  have ht' : 1 ≤ T := (one_le_div (exp_pos _)).mpr ht
  have he : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ a ∈ palette e p,
      DirectedEdge B d a.2 (v a.1) (w a.1) (fun i => position h (z i)) Q H (exp p)
      i l r s := by
    intro i l r s he
    obtain ⟨φ,b,hb,hw⟩ := hedge he
    exact ⟨(φ,b),hb,hw⟩
  obtain ⟨⟨φ,b⟩,ha,σ,D,hs,hd,hr⟩ := selectGraph (b := Prod.snd)
    (v := fun a => v a.1) (w := fun a => w a.1) hg
    (one_div_pos.mpr (exp_pos _)) hU ht' hc hh (exp_pos _).le ht hrev' he
  have heq : 1 / exp p / T = 1 / exp r := by
    have hk := exp_pos p
    have hk' := exp_pos r
    unfold T
    field_simp
  rw [heq] at hd
  exact ⟨φ,b,ha,σ,D,hs,hd,hr⟩

end LastBlock

end
end AffineElliott
end
