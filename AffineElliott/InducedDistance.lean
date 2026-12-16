module

public import AffineElliott.Agreement

/-! # Exact minimization over induced characters -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open DirichletCharacter

variable {f g : ℕ → ℂ} {q b : ℕ} {X t : ℝ}

/-- Charge only the positive part of the prime correlation. -/
def positiveCost (f g : ℕ → ℂ) (X : ℝ) : ℝ :=
  ∑ p ∈ primes X, (1 - max 0 (f p * conj (g p)).re)/(p:ℝ)

theorem twist_zero (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : ¬ n.Coprime q) (t : ℝ) :
    twist χ t n = 0 := by
  rw [twist, MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp hn),zero_mul]

theorem positiveCost_le (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (hb : q ∣ b) (t X : ℝ) :
    positiveCost f (twist χ t) X ≤ distSq f (twist (changeLevel hb χ) t) X := by
  refine sum_le_sum fun p _ => div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) (Nat.cast_nonneg _)
  by_cases hp : p.Coprime b
  · rw [twist,changed_value χ hb hp]
    exact le_max_right ..
  · rw [twist_zero _ hp,map_zero,mul_zero,Complex.zero_re]
    exact le_max_left ..

/-- At a given cutoff one can suppress precisely the primes at which
the real part is negative. The new level need not be small. -/
theorem positiveCost_minimum (f : ℕ → ℂ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    ∃ b : ℕ, 0 < b ∧ ∃ hb : q ∣ b,
      distSq f (twist (changeLevel hb χ) t) X = positiveCost f (twist χ t) X := by
  let S := (primes X).filter (fun p => (f p * conj (twist χ t p)).re < 0)
  let b := q * ∏ p ∈ S, p
  have hb : q ∣ b := dvd_mul_right ..
  have hB : 0 < b := mul_pos hq (prod_pos fun p hp =>
    (mem_filter.mp (mem_filter.mp hp).1).2.pos)
  refine ⟨b,hB,hb,sum_congr rfl fun p hp => ?_⟩
  have pr := (mem_filter.mp hp).2
  by_cases hneg : (f p * conj (twist χ t p)).re < 0
  · have hs : p ∈ S := mem_filter.mpr ⟨hp,hneg⟩
    have hd : p ∣ b := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun n => n) hs) _
    rw [max_eq_left hneg.le,twist_zero _ (mt pr.coprime_iff_not_dvd.mp (not_not.mpr hd)),
      map_zero,mul_zero,Complex.zero_re]
  rw [max_eq_right (le_of_not_gt hneg)]
  by_cases hc : p.Coprime q
  · have hc' : p.Coprime b := hc.mul_right (Nat.coprime_prod_right_iff.mpr fun r hr => by
      have hpr := (mem_filter.mp (mem_filter.mp hr).1).2
      apply (Nat.coprime_primes pr hpr).mpr
      intro he
      exact hneg (he.symm ▸ (mem_filter.mp hr).2))
    rw [twist,changed_value _ _ hc']
    rfl
  · rw [twist_zero _ hc,twist_zero _ (show ¬p.Coprime b from fun h => hc (h.of_dvd_right hb))]

theorem dist_le_double_positiveCost (hf : MultiplicativeDisk f) (χ : DirichletCharacter ℂ q)
    (t X : ℝ) : distSq f (twist χ t) X ≤ 2 * positiveCost f (twist χ t) X := by
  unfold positiveCost distSq
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_div_assoc]
  have h := (mem_filter.mp hp).2.pos
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := Complex.abs_re_le_norm (f p * conj (twist χ t p))
  rw [norm_mul,Complex.norm_conj] at he
  have hy := he.trans ((mul_le_of_le_one_right (norm_nonneg _) (twist_norm χ t h)).trans
    (hf.2.1 p h))
  rcases max_choice 0 (f p * conj (twist χ t p)).re with e|e <;> rw [e] <;>
    linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]

/-- Uniform in the level, including levels larger than the cutoff. -/
theorem primitive_double (hf : MultiplicativeDisk f) (χ : DirichletCharacter ℂ q)
    (t X : ℝ) : distSq f (twist χ.primitiveCharacter t) X ≤ 2 * distSq f (twist χ t) X := by
  have h := positiveCost_le f χ.primitiveCharacter χ.conductor_dvd_level t X
  rw [χ.changeLevel_primitiveCharacter] at h
  exact (dist_le_double_positiveCost hf _ t X).trans (by gcongr)

/-- Exact minimum over the levels of a character, with fixed height. -/
theorem induced_minimum (f : ℕ → ℂ) (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    IsLeast {c : ℝ | ∃ b : ℕ, 0 < b ∧ ∃ hb : q ∣ b,
        distSq f (twist (changeLevel hb χ) t) X = c}
      (positiveCost f (twist χ t) X) := by
  refine ⟨positiveCost_minimum f hq χ t X,?_⟩
  rintro c ⟨b,_,hb,rfl⟩
  exact positiveCost_le f χ hb t X

end
end AffineElliott
end
