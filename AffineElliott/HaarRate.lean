module

public import AffineElliott.SparseCubes
public import AffineElliott.CapTail
public import AffineElliott.CubeFactor

/-! # Quantitative estimate on the full Haar cube in Section 7

All expressions are taken on complete finite quotients before passing to
the limit. The estimate is uniform in every prime-power depth, the size of
the finite band and the period of the small-prime factor.
-/
open Finset Filter OAI.Erdos3
open scoped Topology BigOperators
noncomputable section
namespace AffineElliott.Fibre
@[expose] public section

variable {k W : ℕ}

def constant (d k : ℕ) := cost (d+1) 2 * (4*(k:ℝ))^2

theorem constant_nonneg (d k : ℕ) : 0 ≤ constant d k :=
  mul_nonneg (cost_nonneg _ (by norm_num)) (sq_nonneg _)

theorem residue_eq (s q : ℕ) (u : ℕ → ℂ) :
    residueMoment s q u = (moment s q u).re := by
  by_cases h : q = 0
  · simp [residueMoment,moment,h]
  let : NeZero q := ⟨h⟩
  rw [residueMoment_eq,moment_eq]

/-- The two estimates with the same constant at each finite level. -/
theorem finite_tail (r : Reading k W) (hW : 0 < W) (d : ℕ) :
    |residueMoment (d+1) r.modulus r.row -
      ‖r.scalar‖^(2^(d+1)) * residueMoment (d+1) r.Q r.U| ≤ constant d k / W ∧
    |residueMoment (d+1) r.modulus r.residual| ≤ constant d k / W := by
  have h := mul_le_mul_of_nonneg_left (square_reciprocal_tail hW r.large)
    (constant_nonneg d k)
  rw [← mul_div_assoc,mul_one] at h
  obtain ⟨h₁,h₂⟩ := r.bounds d
  simp only [residue_eq]
  constructor
  · have he := (Complex.abs_re_le_norm _).trans (h₁.trans h)
    simpa only [Complex.sub_re,← Complex.ofReal_pow,Complex.re_ofReal_mul] using he
  · exact (Complex.abs_re_le_norm _).trans (h₂.trans h)

/-- The full and centred estimates for any limits of the complete-quotient
moments. The scalar is the product of the one-prime averages. The paper
uses s = d + 1, D = 2^s and P = U T. -/
theorem haar_tail (r : ℕ → Reading k W) (hW : 0 < W) (d : ℕ)
    {P U V : ℝ} {a : ℂ}
    (hp : Tendsto (fun i => residueMoment (d+1) (r i).modulus (r i).row) atTop (𝓝 P))
    (hu : Tendsto (fun i => residueMoment (d+1) (r i).Q (r i).U) atTop (𝓝 U))
    (hv : Tendsto (fun i => residueMoment (d+1) (r i).modulus (r i).residual) atTop (𝓝 V))
    (ha : Tendsto (fun i => (r i).scalar) atTop (𝓝 a)) :
    |P - ‖a‖^(2^(d+1)) * U| ≤ constant d k / W ∧ |V| ≤ constant d k / W := by
  exact ⟨le_of_tendsto (hp.sub ((ha.norm.pow _).mul hu)).abs
    (Eventually.of_forall fun i => (finite_tail (r i) hW d).1),
    le_of_tendsto hv.abs (Eventually.of_forall fun i => (finite_tail (r i) hW d).2)⟩

end
end AffineElliott.Fibre
end
