module

public import AffineElliott.SlopeBounds

/-! # Sparse regions of small derivatives for the affine logarithms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {v t : Fin k → ℝ} {x X T : ℝ}
  {I J : Finset ℕ}

def lossPower (k : ℕ) := k*k+1

def packingCost (v : Fin k → ℝ) (d : ℕ) :=
  (k:ℝ)*(k*k.factorial)*(3^(d+1)+taylorCost v d)*9^(k*k)

def slopeFloor (X T B : ℝ) (k d : ℕ) := B/(X^(d+1)*T^(lossPower k))

def smallSlope (v t : Fin k → ℝ) (X T : ℝ) (d : ℕ) (x : ℝ) :=
  |logSlope v t d x| < slopeFloor X T (momentSize v t X) k d

theorem slope_packing (hv : Function.Injective v) (hX : 2*shiftRadius v ≤ X)
    (hi : InScale X I) (hb : 0 < momentSize v t X) (ht : 1 ≤ T) (hR : T^(lossPower k) ≤ X)
    (d : ℕ) (hp : packingCost v d < T) :
    SparseCells I (smallSlope v t X T d) (X/T) k := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge v]
  have hx := zero_lt_one.trans_le h₀
  have ht' := zero_lt_one.trans_le ht
  intro x he hs
  have hu (i) := (he i).1.bounds hi h₀
  obtain ⟨h₁,h₂⟩ := inverse_points ht hx hu hs
  let B := momentSize v t X
  let E := (3^(d+1)+taylorCost v d) * (B / T^(lossPower k))
  have hE : 0 ≤ E := mul_nonneg (add_nonneg (by positivity) (taylorCost_nonneg _ _))
    (div_nonneg hb.le (by positivity))
  have hl := interpolate_bound (by linarith : 1 ≤ 9*T) h₁ h₂ hE
    (u:=logCoeff v t X d) (fun i => slope_small hv hX (hu i).1 (hu i).2
      (by positivity) hR d (le_of_lt (he i).2))
  have hm : B ≤ (packingCost v d/T)*B := by
    refine (sum_le_card_nsmul _ _ _ (fun l _ => (logCoeff_ge _ _ hx _ l).trans (hl l))).trans_eq ?_
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold E B packingCost lossPower
    rw [pow_succ T (k*k),mul_pow]
    field_simp
  exact (lt_irrefl B) (hm.trans_lt (mul_lt_of_lt_one_left hb ((div_lt_one ht').mpr hp)))

def slopeMajorant (v : Fin k → ℝ) (d : ℕ) := 1 + slopeCost v d + slopeCost v (d+1)

theorem slopeMajorant_ge (v : Fin k → ℝ) (d : ℕ) : 1 ≤ slopeMajorant v d := by
  unfold slopeMajorant
  linarith [slopeCost_nonneg v d,slopeCost_nonneg v (d+1)]

theorem regular_log (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (t : Fin k → ℝ) (T : ℝ) (d : ℕ)
    (he : ∀ x, Cells I x → ¬ smallSlope (beta a b) t X T d x) :
    let B := momentSize (beta a b) t X
    let C := slopeMajorant (beta a b) d
    Jet I (logPhase a b t) d (slopeFloor X T B k d) (C * B / X^(d+1)) (C * B / X^(d+2)) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx := zero_lt_one.trans_le h₀
  have hb := momentSize_nonneg (beta a b) t hx.le
  apply logPhase_jet ha hi hX
  intro x h
  have hh := slope_upper ha.2.2 hX (h.bounds hi h₀).1 t
  refine ⟨le_of_not_gt (he x h),(hh d).trans ?_,(hh (d+1)).trans ?_⟩
  · gcongr
    unfold slopeMajorant
    linarith [slopeCost_nonneg (beta a b) (d+1)]
  · gcongr
    unfold slopeMajorant
    linarith [slopeCost_nonneg (beta a b) d]

end
end AffineElliott
end
