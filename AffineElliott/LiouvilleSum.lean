module

public import AffineElliott.GeometricBudget

/-! # Summing the Liouville charge by telescoping geometric bands -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {q p : ℕ} {D b A X η t y : ℝ}

def signPotential (η c t x : ℝ) :=
  (1-η) * log (log x) + c * cosMinor (|t| * log x)

theorem geometric_points (D b : ℝ) : IntervalPoints D b (Ico ⌈D⌉₊ ⌈b⌉₊) := by
  simp only [IntervalPoints,mem_Ico,Nat.ceil_le,Nat.lt_ceil]
  exact ⟨fun _ h => ⟨h.1,h.2.le⟩,fun _ h h' => ⟨h.le,h'⟩⟩

theorem split_geometric (hb : b ≤ y) (hy : 0 ≤ y) (h : D ≤ b) (f : ℕ → ℝ) :
    ∑ p ∈ highPrimes D y, f p = (∑ p ∈ Ico ⌈D⌉₊ ⌈b⌉₊ with p.Prime, f p) +
      ∑ p ∈ highPrimes b y, f p := by
  have he : highPrimes D y = (Ico ⌈D⌉₊ ⌈b⌉₊).filter Nat.Prime ∪ highPrimes b y := by
    ext p
    rw [mem_union,mem_filter,mem_Ico,Nat.ceil_le,Nat.lt_ceil,high_mem hy,high_mem hy]
    constructor
    · rintro ⟨pr,h₁,h₂⟩
      rcases lt_or_ge (p:ℝ) b with e|e
      · exact Or.inl ⟨⟨h₂,e⟩,pr⟩
      exact Or.inr ⟨pr,h₁,e⟩
    · rintro (⟨⟨a,r⟩,c⟩|⟨a,r,c⟩)
      · exact ⟨c,r.le.trans hb,a⟩
      exact ⟨a,r,h.trans c⟩
  rw [he,sum_union]
  refine disjoint_left.mpr fun p hp hg => ?_
  have e := (mem_Ico.mp (mem_filter.mp hp).1).2
  exact (Nat.lt_ceil.mp e).not_ge ((high_mem hy).mp hg).2.2

theorem sign_step (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 ≤ A) (he : 0 < η) (he' : η ≤ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℝ, (log X)^10 ≤ D → D ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^A → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
      |t| ≤ X^A →
      signPotential η (principalFlag χ) t ((1+η)*D) - signPotential η (principalFlag χ) t D ≤
        (1+η) * ∑ p ∈ Ico ⌈D⌉₊ ⌈(1+η)*D⌉₊ with p.Prime, charge liou (twist χ t) p := by
  filter_upwards [prime_error_budget he he' A,eventually_ge_atTop 2,
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop |>.eventually_ge_atTop 2]
    with X herr hx hp D hd hl q hq hq' χ t ht
  have hD : 2 ≤ D := hp.trans hd
  have hD' : 0 < D := by linarith
  have h := band_liou_lower hGRH hA hx hD
    (hl.trans (le_self_pow₀ (by linarith) (by decide)))
    (show D ≤ (1+η)*D by nlinarith) (by nlinarith) (geometric_points _ _) χ hq' ht
  apply le_of_mul_le_mul_left _ hD'
  unfold bandPrimitive at h
  unfold signPotential
  linarith only [h,herr D hd hl]

theorem sign_short {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (t : ℝ)
    (he : 0 < η) (hd : 0 < D) (hl : 1 ≤ log D) (hy : D ≤ y) (hs : y < 2*D) :
    signPotential η c t y - signPotential η c t D ≤ 5 := by
  have hl₁ := zero_lt_one.trans_le hl
  have h := log_le_log hd hy
  have hy' := hl₁.trans_le h
  have h₁ : log (log y) - log (log D) ≤ 1 := by
    have hh := log_le_log (hd.trans_le hy) hs.le
    rw [log_mul (by norm_num) hd.ne'] at hh
    rw [← log_div hy'.ne' hl₁.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have hg : log y / log D ≤ 2 := (div_le_iff₀ hl₁).mpr
      (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    linarith
  have hd' := cosMinor_range (mul_nonneg (abs_nonneg t) hl₁.le)
  have hy'' := cosMinor_range (mul_nonneg (abs_nonneg t) hy'.le)
  unfold signPotential
  nlinarith [log_le_log hl₁ h, mul_nonneg hc hd'.1,
    mul_le_mul hc' hy''.2 hy''.1 zero_le_one]

end
end AffineElliott
end
