module

public import AffineElliott.MovingCutoff

/-! # A lower bound against every frequency and every character -/
open Real Finset Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott.Frequency
@[expose] public section

variable {B Y U X Z C : ℝ} {p n : ℕ}

/-- Vanish if a prime factor lies in (B,Y] or above U. -/
def allowed (B Y U : ℝ) (n : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ U ∧ ((p:ℝ) ≤ B ∨ Y < p)

def mask (B Y U : ℝ) (n : ℕ) : ℂ :=
  if allowed B Y U n then 1 else 0

theorem mask_binary (B Y U : ℝ) (n : ℕ) : mask B Y U n = 0 ∨ mask B Y U n = 1 := by
  unfold mask
  split <;> simp

theorem mask_mul (B Y U : ℝ) (m n : ℕ) :
    mask B Y U (m*n) = mask B Y U m * mask B Y U n := by
  have h : allowed B Y U (m*n) ↔ allowed B Y U m ∧ allowed B Y U n := by
    refine ⟨fun h => ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _)⟩,?_⟩
    exact fun ⟨hm,hn⟩ p hp hd => (hp.dvd_mul.mp hd).elim (hm p hp) (hn p hp)
  simp only [mask,h]
  split_ifs <;> simp_all

theorem mask_disk (B Y U : ℝ) : MultiplicativeDisk (mask B Y U) := by
  refine ⟨?_,fun n _ => ?_,fun m n _ _ _ => mask_mul B Y U m n⟩
  · exact ite_eq_left (fun p hp hd => (hp.not_dvd_one hd).elim)
  · rcases mask_binary B Y U n with h|h <;> simp [h]

def mass (B Y : ℝ) := ∑ p ∈ primes Y \ primes B, 1/(p:ℝ)

theorem mass_eq (h : B ≤ Y) :
    mass B Y = (∑ p ∈ primes Y, 1/(p:ℝ)) - (∑ p ∈ primes B, 1/(p:ℝ)) :=
  sum_sdiff_eq_sub (primes_mono h)

theorem mass_nonneg (B Y : ℝ) : 0 ≤ mass B Y :=
  sum_nonneg fun _ _ => by positivity

theorem lower (hb : 0 ≤ B) (hy : B ≤ Y) (hu : Y ≤ U) (hz : Y ≤ Z)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    mass B Y + mass U Z ≤ distSq (mask B Y U) (twist χ t) Z := by
  let s := primes Y \ primes B
  let d := primes Z \ primes U
  have hn (p) (hp : p ∈ s ∪ d) : mask B Y U p = 0 := by
    have hn : ¬ allowed B Y U p := by
      intro h
      rcases mem_union.mp hp with hs|hd
      · obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨hp',hpY⟩ := (primes_mem (hb.trans hy)).mp h₁
        exact h₂ ((primes_mem hb).mpr ⟨hp',(h p hp' dvd_rfl).2.resolve_right hpY.not_gt⟩)
      · obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hd
        have hp' := (mem_filter.mp h₁).2
        exact h₂ ((primes_mem ((hb.trans hy).trans hu)).mpr ⟨hp',(h p hp' dvd_rfl).1⟩)
    exact ite_eq_right hn
  have hi : s ∪ d ⊆ primes Z := by
    intro p hp
    exact (mem_union.mp hp).elim (fun hs => primes_mono hz (Finset.mem_sdiff.mp hs).1)
      (fun hd => (Finset.mem_sdiff.mp hd).1)
  have hdis : Disjoint s d := by
    refine disjoint_left.mpr fun p hp hd => ?_
    exact (Finset.mem_sdiff.mp hd).2 (primes_mono hu (Finset.mem_sdiff.mp hp).1)
  calc
    _ = ∑ p ∈ s ∪ d, 1/(p:ℝ) := (sum_union hdis).symm
    _ = ∑ p ∈ s ∪ d, (1 - (mask B Y U p * conj (twist χ t p)).re)/(p:ℝ) := by
      exact sum_congr rfl fun p hp => by simp [hn p hp]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi fun p hp _ =>
      div_nonneg (summand_budget (mask_disk B Y U) χ t (mem_filter.mp hp).2).1 (by positivity)

theorem tail_lower : ∀ᶠ X : ℝ in atTop, ∀ Z : ℝ,
    penalty X Z ≤ mass (X^2) Z + 3 := by
  have hm := mass_error zero_lt_one
  filter_upwards [eventually_gt_atTop 1, hm] with X hx h Z
  have hs : X ≤ X^2 := by nlinarith
  have hp := zero_lt_one.trans hx
  have hu := hx.trans_le hs
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rcases le_total Z (X^2) with hz|hz
  · have hh : log (max X Z) / log X ≤ 2 := by
      rw [div_le_iff₀ (log_pos hx)]
      have hh' := log_le_log (hp.trans_le (le_max_left X Z)) (max_le hs hz)
      simpa [log_pow] using hh'
    have h' := log_le_log (div_pos (log_pos (hx.trans_le (le_max_left X Z))) (log_pos hx)) hh
    exact (h'.trans hl).trans (by linarith [mass_nonneg (X^2) Z])
  · have hX := abs_le.mp (h (X^2) hs)
    have hZ := abs_le.mp (h Z (hs.trans hz))
    rw [log_pow] at hX
    have h₂ : log (((2:ℕ):ℝ) * log X / log X) = log 2 := by
      rw [mul_div_cancel_right₀ _ (log_pos hx).ne']
      norm_num
    rw [h₂] at hX
    rw [penalty,max_eq_right (hs.trans hz),mass_eq hz]
    linarith

theorem arbitrarily_large_mass (B C : ℝ) :
    ∃ Y : ℝ, B ≤ Y ∧ C ≤ mass B Y := by
  have h : Tendsto (fun Y : ℝ => ∑ p ∈ primes Y, 1/(p:ℝ)) atTop atTop := by
    have ht : Tendsto Erdos970.Mertens.E₂p atTop (𝓝 0) :=
      (Asymptotics.isLittleO_one_iff ℝ).mp Erdos970.Mertens.E₂p.bound'
    simp_rw [RoughPair.prime_sum_eq]
    exact Tendsto.atTop_add (tendsto_atTop_add_const_right _ _
      (tendsto_log_atTop.comp tendsto_log_atTop)) ht
  obtain ⟨Y,hY,hC⟩ := ((eventually_ge_atTop B).and (h.eventually
    (eventually_ge_atTop (C + ∑ p ∈ primes B, 1/(p:ℝ))))).exists
  exact ⟨Y,hY,by rw [mass_eq hY,le_sub_iff_add_le]; exact hC⟩

/-- A fixed finite set of forbidden primes pays any constant cost.
The primes above X² pay the variable cost. -/
theorem mask_lower (hb : 0 ≤ B) (C : ℝ) :
    ∃ Y : ℝ, B ≤ Y ∧ ∀ᶠ X : ℝ in atTop, ∀ Z : ℝ, Y ≤ Z →
      ∀ q : ℕ, ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        C + penalty X Z ≤ distSq (mask B Y (X^2)) (twist χ t) Z := by
  obtain ⟨Y,hy,hc⟩ := arbitrarily_large_mass B (C+3)
  refine ⟨Y,hy,?_⟩
  filter_upwards [tail_lower,eventually_ge_atTop Y,eventually_gt_atTop 1]
    with X hm hx hx' Z hz q χ t
  exact le_trans (by linarith [hm Z]) (lower hb hy (hx.trans (by nlinarith : X ≤ X^2)) hz χ t)

end
end AffineElliott.Frequency
end
