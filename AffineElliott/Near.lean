module

public import AffineElliott.Candidate

/-! # Subtraction in the aligned character and frequency range -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X A x z V κ : ℝ} {s : PhaseSite} {c : Candidate} {b : ℕ} [NeZero b]
    {ψ : DirichletCharacter ℂ b}

def tested (ψ : DirichletCharacter ℂ b) (t x : ℝ) (f : ℕ → ℂ) :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, f n * twist ψ t n

omit [NeZero b] in
theorem tested_subtract (s : PhaseSite) (H : ℕ → ℂ) (X z : ℝ)
    (ψ : DirichletCharacter ℂ b) (t x : ℝ) :
    tested ψ t x (s.residual X z H) =
      (tested ψ t x s.value - s.amplitude X z H * tested ψ t x (s.model z H)) / 2 := by
  rw [tested,tested,tested,mul_sum,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun n hn => ?_
  rw [PhaseSite.residual,PhaseSite.approx,positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  ring

theorem tested_bound {u v a w : ℂ} {E : ℝ} (h : u = (v - a * w) / 2)
    (ha : ‖a‖ ≤ 1) (hv : ‖v‖ ≤ E) (hg : ‖w‖ ≤ E) : ‖u‖ ≤ E := by
  rw [h,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hh : ‖a * w‖ ≤ E := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hg
  linarith [norm_sub_le v (a * w)]

theorem tested_aligned (s : PhaseSite) (X : ℝ) (hzy : z ≤ s.cutoff)
    (ha : Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ))) (t : ℝ) (hx : 0 < x) :
    tested ψ t x (s.residual X z c.H) =
      tmean (c.t+t) x (unitsOnly b (s.centered X z c.H)) * x / 2 := by
  rw [tmean,div_mul_cancel₀ _ (by exact_mod_cast hx.ne'),sum_div,tested]
  refine sum_congr rfl fun n hn => ?_
  have h := (mem_Ioc.mp hn).1
  rw [s.residual_eq X c.phase hzy h,div_mul_eq_mul_div,
    mul_comm (c.H n),mul_assoc _ (c.H n),Candidate.H,fullTwist_pair c.primitive ha t c.t h,
    unitsOnly]
  split <;> simp

theorem Candidate.fits.near (hc : c.fits s X A (κ^2)) (hr : DriftRange s X z κ V)
    (ha : Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ))) (hb : (b:ℝ) ≤ z)
    (hb' : 1+log b ≤ V) {t : ℝ} (hx : 0 < x) (he : |log x-log X| ≤ V^60/4)
    (ht : (3+|c.t+t| * log x)*log s.cutoff ≤ exp (V^60)) :
    ‖tested ψ t x (s.residual X z c.H)‖ ≤ 43000*x/V^18 := by
  rw [tested_aligned s X hr.nested ha t hx,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hh := hc.mask hr hb hb' hx he ht
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hx.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end AffineElliott
end
