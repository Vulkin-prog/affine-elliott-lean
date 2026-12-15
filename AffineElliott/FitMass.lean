module

public import AffineElliott.FullTwist
public import AffineElliott.DiffBand
public import AffineElliott.PrimitiveFit

/-! # A divisor budget from the original pretentious distance -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {q p : ℕ} {χ : DirichletCharacter ℂ q} {f g : ℕ → ℂ} {X y t κ : ℝ}

def ratio (f g : ℕ → ℂ) (n : ℕ) : ℂ := f n * conj (g n)

theorem ratio_phase (hf : Phase f) (hg : Phase g) : Phase (ratio f g) := hf.mul hg.bar

theorem ratio_mul (f : ℕ → ℂ) (hg : Phase g) {n : ℕ} (hn : 0 < n) :
    g n * ratio f g n = f n := by
  rw [ratio,mul_left_comm,hg.cancel hn,mul_one]

theorem unit_diff {w : ℂ} (h : ‖w‖ = 1) : ‖w-1‖^2 = 2*(1-w.re) := by
  have e := Complex.sq_norm w
  rw [h,Complex.normSq_apply] at e
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linarith

/-- Even where the twist is zero the discrepancy is exactly one, which
pays for the worst possible squared distance to a unit. -/
theorem ratio_charge [NeZero q] (hf : Phase f) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (hp : 0 < p) :
    ‖ratio f (fullTwist χ t) p - 1‖^2 ≤ 4*(1 - (f p * conj (twist χ t p)).re) := by
  have h := (ratio_phase hf (fullTwist_phase χ t)).2 _ hp
  by_cases e : p.Coprime q
  · have he := unit_diff h
    unfold ratio at he
    rw [fullTwist_unit _ _ hp e] at he
    unfold ratio
    rw [fullTwist_unit _ _ hp e]
    linarith [sq_nonneg ‖f p * conj (twist χ t p) - 1‖]
  have hz := χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp e)
  have hu := norm_sub_le (ratio f (fullTwist χ t) p) 1
  rw [h,norm_one] at hu
  simp only [twist,hz,zero_mul,map_zero,mul_zero,Complex.zero_re,sub_zero,mul_one]
  nlinarith [norm_nonneg (ratio f (fullTwist χ t) p - 1)]

theorem fit_exponent [NeZero q] (hf : Phase f) (hκ : 0 < κ)
    (hs : ∀ p : ℕ, p.Prime → g p = 1 ∨ g p = ratio f (fullTwist χ t) p)
    (hM : ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X))
    (hd : distSq f (twist χ t) y ≤ κ^2 * log (log X)) :
    ∑ p ∈ primes y, 2*‖g p - 1‖/p ≤ 6*κ*log (log X) := by
  apply le_of_mul_le_mul_left _ hκ
  calc
    _ ≤ κ^2 * (∑ p ∈ primes y, 1/(p:ℝ)) + 4*distSq f (twist χ t) y := by
      rw [distSq,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp => ?_
      have pr := (mem_filter.mp hp).2
      have hu := ratio_charge hf χ t pr.pos
      have hl : ‖g p-1‖^2 ≤ ‖ratio f (fullTwist χ t) p - 1‖^2 := by
        rcases hs p pr with he|he
        · rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
          positivity
        rw [he]
      rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [hu,hl,sq_nonneg (κ-‖g p-1‖)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg κ),hd]

theorem mertens_twice :
    ∀ᶠ X : ℝ in atTop, ∀ y : ℝ, y ≤ X → ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X) := by
  obtain ⟨C,h⟩ := prefix_mertens
  filter_upwards [eventually_ge_atTop 2,loglog_grows.eventually_ge_atTop C] with X hx hl
  intro y hy
  refine (sum_le_sum_of_subset_of_nonneg (primes_mono hy) (fun _ _ _ => by positivity)).trans ?_
  linarith [(abs_le.mp (h X hx)).2]

theorem fit_mass [NeZero q] (hf : Phase f) (hg : Phase g) (hκ : 0 < κ)
    (hs : ∀ p : ℕ, p.Prime → g p = 1 ∨ g p = ratio f (fullTwist χ t) p)
    (hz : ∀ p : ℕ, p.Prime → y < p → g p = 1)
    (hM : ∑ p ∈ primes y, 1/(p:ℝ) ≤ 2*log (log X))
    (hd : distSq f (twist χ t) y ≤ κ^2 * log (log X))
    {V : ℝ} (hv : exp (6*κ*log (log X)) ≤ V) : MassBound g V := by
  intro N
  exact (diff_mass hg hz N).trans ((exp_le_exp.mpr (fit_exponent hf hκ hs hM hd)).trans hv)

end
end AffineElliott
end
