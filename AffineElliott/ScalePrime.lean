module

public import AffineElliott.FreeModel
public import AffineElliott.MoveMoments

/-! # A prime change of variables preserving marks and all model scalars -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {p n : ℕ} {X y z K : ℝ} {s : GeneralSite} {c : Candidate}

/-- Remove just one copy of the scaling prime, even at a higher power. -/
def peel (p : ℕ) (n : ℕ) := if p ∣ n then n / p else n

theorem peel_pos (hp : p.Prime) (hn : 0 < n) : 0 < peel p n := by
  unfold peel
  split
  · exact Nat.div_pos (Nat.le_of_dvd hn ‹p ∣ n›) hp.pos
  exact hn

theorem peel_dvd (p n : ℕ) : peel p n ∣ n := by
  unfold peel
  split
  · exact Nat.div_dvd_of_dvd ‹p ∣ n›
  exact dvd_refl _

theorem peel_mul (hp : p.Prime) {m : ℕ} (h : m.Coprime n) :
    peel p (m*n) = peel p m * peel p n := by
  by_cases hm : p ∣ m
  · have hn := hp.coprime_iff_not_dvd.mp (h.of_dvd_left hm)
    simp only [peel,ite_eq_left hm,ite_eq_right hn,ite_eq_left (dvd_mul_of_dvd_left hm n)]
    rw [mul_comm m n, Nat.mul_div_assoc _ hm, mul_comm]
  by_cases hn : p ∣ n
  · simp only [peel,ite_eq_right hm,ite_eq_left hn,ite_eq_left (dvd_mul_of_dvd_right hn m)]
    exact Nat.mul_div_assoc _ hn
  simp only [peel,ite_eq_right hm,ite_eq_right hn,ite_eq_right (mt hp.dvd_mul.mp (not_or.mpr ⟨hm,hn⟩))]

def expand (hp : p.Prime) (s : GeneralSite) : GeneralSite where
  cutoff := s.cutoff
  f := fun n => s.f (peel p n)
  B := s.B
  mult := by
    refine ⟨by simp [peel,hp.not_dvd_one,s.mult.1],
      fun n hn => s.mult.2.1 _ (peel_pos hp hn),?_⟩
    intro m n hm hn h
    simp only [peel_mul hp h]
    exact s.mult.2.2 _ _ (peel_pos hp hm) (peel_pos hp hn)
      ((h.of_dvd_left (peel_dvd p m)).of_dvd_right (peel_dvd p n))
  bounded := s.bounded

theorem expand_value (hp : p.Prime) (hy : p ≤ s.cutoff) (n : ℕ) :
    (expand hp s).value (p*n) = s.value n := by
  by_cases hn : n = 0
  · simp [hn,GeneralSite.value,marked,positivePart]
  have hh := Nat.pos_of_ne_zero hn
  simp only [GeneralSite.value,marked,positivePart,expand,ite_eq_right hn,
    ite_eq_right (mul_pos hp.pos hh).ne',smooth_mul _ hp.pos hh,rough_mul _ hp.pos hh,
    smooth_prime _ hp,ite_eq_left hy,rough_prime _ hp,ite_eq_right (not_lt.mpr hy),one_mul,peel,
    ite_eq_left (dvd_mul_right p _),Nat.mul_div_cancel_left _ hp.pos]

theorem expand_model (hp : p.Prime) (hz : p ≤ z) (c : Candidate) (s : GeneralSite)
    (hn : 0 < n) : (expand hp s).model z c.H (p*n) = s.model z c.H n := by
  rw [GeneralSite.model_exact _ _ c.phase (mul_pos hp.pos hn),s.model_exact _ c.phase hn,
    smooth_mul z hp.pos hn,rough_mul z hp.pos hn,smooth_prime _ hp,ite_eq_left hz,rough_prime _ hp,
    ite_eq_right (not_lt.mpr hz),one_mul]
  simp only [expand,peel,ite_eq_left (dvd_mul_right p _),Nat.mul_div_cancel_left _ hp.pos]

theorem expand_amplitude (hp : p.Prime) (hz : p ≤ z) (c : Candidate) (s : GeneralSite)
    (X : ℝ) : (expand hp s).amplitude X z c.H = s.amplitude X z c.H := by
  rw [GeneralSite.amplitude,GeneralSite.amplitude,tmean_zero,tmean_zero]
  refine congrArg (· / (X:ℂ)) (sum_congr rfl ?_)
  intro d hd
  have hd' := (mem_Ioc.mp hd).1
  have h₁ : ¬p ∣ rough z d := by
    intro h
    have hh := (Nat.mem_divisors.mpr ⟨h,(parts_pos z hd').2.ne'⟩)
    rw [← rough_divisors z hd'] at hh
    have he := (mem_filter.mp hh).2
    rw [smooth_prime _ hp,ite_eq_left hz] at he
    exact hp.ne_one he
  have h₂ : ¬p ∣ smooth s.cutoff (rough z d) := fun h =>
    h₁ (dvd_trans h (smooth_dvd (parts_pos z hd').2 _))
  simp only [GeneralSite.middle,middlePart,ratio,expand,peel,ite_eq_right h₂]

theorem expand_approx (hp : p.Prime) (hz : p ≤ z) (c : Candidate) (s : GeneralSite)
    (X : ℝ) (n : ℕ) : (expand hp s).approx X z c.H (p*n) = s.approx X z c.H n := by
  by_cases hn : n = 0
  · simp [GeneralSite.approx,positivePart,hn]
  have hh := Nat.pos_of_ne_zero hn
  rw [GeneralSite.approx,GeneralSite.approx,expand_amplitude hp hz]
  simp only [positivePart,ite_eq_right hn,ite_eq_right (mul_pos hp.pos hh).ne',
    expand_model hp hz c s hh]

theorem one_prime {f g : ℕ → ℂ} (hf : MultiplicativeDisk f) (hg : MultiplicativeDisk g)
    (hp : p.Prime) (he : ∀ r : ℕ, r.Prime → r ≠ p → f r = g r) (c : Candidate) (y : ℝ) :
    distSq f (twist c.χ c.t) y ≤ distSq g (twist c.χ c.t) y + 1 := by
  unfold distSq
  have hsum : (∑ r ∈ primes y, if r = p then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> simp
  refine le_trans ?_ (add_le_add le_rfl hsum)
  rw [← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  by_cases h : r = p
  · subst r
    rw [ite_eq_left rfl]
    have h₀ := (summand_budget hg c.χ c.t hp).1
    have h₁ := (summand_budget hf c.χ c.t hp).2
    have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by linarith : 0 < (p:ℝ))]
    linarith
  rw [he r (mem_filter.mp hr).2 h,ite_eq_right h,add_zero]

theorem expand_prime (hp : p.Prime) (s : GeneralSite) (r : ℕ) (hr : r.Prime) (hne : r ≠ p) :
    (expand hp s).f r = s.f r := by
  have h : ¬p ∣ r := fun he => hne (Nat.prime_dvd_prime_iff_eq hp hr |>.mp he).symm
  simp only [expand,peel,ite_eq_right h]

theorem expand_fit (hp : p.Prime) (hf : FixedFit s c K) : FixedFit (expand hp s) c (K+1) :=
  ⟨hf.1.trans (le_add_of_nonneg_right zero_le_one),
    (one_prime (expand hp s).mult s.mult hp (expand_prime hp s) c s.cutoff).trans
      (add_le_add hf.2 le_rfl)⟩

theorem contract_fit (hp : p.Prime) (hf : FixedFit (expand hp s) c K) : FixedFit s c (K+1) :=
  ⟨hf.1.trans (le_add_of_nonneg_right zero_le_one),
    (one_prime s.mult (expand hp s).mult hp (fun r hr h => (expand_prime hp s r hr h).symm)
      c s.cutoff).trans (add_le_add hf.2 le_rfl)⟩

end Directions

end
end AffineElliott
end
