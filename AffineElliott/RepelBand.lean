module

public import AffineElliott.Repel

/-! # From dyadic repulsion to separation on the common range -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla.PrimeTwist

def highPrimes (P y : ℝ) := (primes y).filter fun p : ℕ => P ≤ p

theorem high_mem {P y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ highPrimes P y ↔ p.Prime ∧ (p:ℝ) ≤ y ∧ P ≤ p := by
  rw [highPrimes,mem_filter,primes_mem hy,and_assoc]

theorem high_small {P y : ℝ} (hP : 1 ≤ P) (hy : 0 ≤ y) (h : y < 2*P) :
    ∑ p ∈ highPrimes P y, 1/(p:ℝ) ≤ 3 := by
  have hp := zero_lt_one.trans_le hP
  have he : ((highPrimes P y).card:ℝ) ≤ (⌊y⌋₊:ℝ)+1 := by
    have hs : highPrimes P y ⊆ range (⌊y⌋₊+1) :=
      Subset.trans (filter_subset _ _) (filter_subset _ _)
    exact_mod_cast (card_le_card hs).trans (card_range _).le
  apply (sum_le_card_nsmul _ _ (1/P) ?_).trans
  · rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hp]
    linarith [Nat.floor_le hy]
  intro p hq
  exact one_div_le_one_div_of_le hp ((high_mem hy).mp hq).2.2

theorem high_split {P y : ℝ} (hy : 0 ≤ y) (h : 2*P ≤ y) (f : ℕ → ℝ) :
    ∑ p ∈ highPrimes P y, f p =
      ∑ p ∈ dyadicPrimes P, f p + ∑ p ∈ highPrimes (2*P) y, f p := by
  have he : highPrimes P y = dyadicPrimes P ∪ highPrimes (2*P) y := by
    ext p
    rw [mem_union,mem_dyadicPrimes,high_mem hy,high_mem hy]
    constructor
    · rintro ⟨pr,h₁,h₂⟩
      rcases lt_or_ge (p:ℝ) (2*P) with e|e
      · exact Or.inl ⟨h₂,e,pr⟩
      exact Or.inr ⟨pr,h₁,e⟩
    · rintro (⟨a,b,c⟩|⟨a,b,c⟩)
      · exact ⟨c,b.le.trans h,a⟩
      exact ⟨a,b,by linarith [Nat.cast_nonneg (α:=ℝ) p]⟩
  rw [he,sum_union]
  exact disjoint_left.mpr fun p h₁ h₂ =>
    (mem_dyadicPrimes.mp h₁).2.1.not_ge ((high_mem hy).mp h₂).2.2

theorem high_repel {P y : ℝ} (hP : 1 ≤ P) (hy : 0 ≤ y)
    {f g : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g)
    (h : ∀ D : ℝ, P ≤ D → 2*D ≤ y →
      ‖∑ p ∈ dyadicPrimes D, f p * conj (g p)‖ ≤ ((dyadicPrimes D).card:ℝ)/2) :
    ∑ p ∈ highPrimes P y, 1/(p:ℝ) ≤ 3 + 4 * ∑ p ∈ highPrimes P y, charge f g p := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt y (show (1:ℝ) < 2 by norm_num)
  have he : y < 2^n * P := hn.trans_le (le_mul_of_one_le_right (by positivity) hP)
  clear hn
  induction n generalizing P with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact (high_small hP hy (by linarith)).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (sum_nonneg fun _ hp => charge_nonneg hf hg ((high_mem hy).mp hp).1)))
  | succ n ih =>
    rcases lt_or_ge y (2*P) with h₁|h₁
    · exact (high_small hP hy h₁).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (sum_nonneg fun _ hp => charge_nonneg hf hg ((high_mem hy).mp hp).1)))
    rw [pow_succ,mul_assoc] at he
    have hw := ih (P:=2*P) (by linarith) (fun D hD => h D (by linarith)) he
    have hk := dyadic_repulsion (zero_lt_one.trans_le hP) hf hg (h _ le_rfl h₁)
    rw [high_split hy h₁,high_split hy h₁ (charge f g)]
    linarith

theorem high_difference {P y : ℝ} (hy : 0 ≤ y) {f g : ℕ → ℂ} (hf : CompleteDisk f)
    (hg : CompleteDisk g) (h : ∀ p ∈ primes y, f p = g p)
    {q b : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) (s t : ℝ) :
    ∑ p ∈ highPrimes P y, charge (twist χ s) (twist ψ t) p ≤
    2*distSq f (twist χ s) y + 2*distSq g (twist ψ t) y := by
  have sub : highPrimes P y ⊆ primes y := filter_subset _ _
  change _ ≤ 2*∑ p ∈ primes y, charge f (twist χ s) p + 2*∑ p ∈ primes y, charge g (twist ψ t) p
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro p hp
    have pr := ((high_mem hy).mp hp).1
    simp only [charge,← h p (sub hp),← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (discrepancy_triangle (hf.2.1 p pr.pos)
      (twist_norm χ s pr.pos) (twist_norm ψ t pr.pos)) (by positivity)
  intro p hp _
  have pr := (mem_filter.mp hp).2
  exact add_nonneg (mul_nonneg (by norm_num) (charge_nonneg hf (twist_disk _ _) pr))
    (mul_nonneg (by norm_num) (charge_nonneg hg (twist_disk _ _) pr))

theorem high_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ P y : ℝ, 2 ≤ P → P ≤ y →
    log (log y) - log (log P) - C ≤ ∑ p ∈ highPrimes P y, 1/(p:ℝ) := by
  obtain ⟨C,hC,h⟩ := band_mertens
  refine ⟨C,hC,fun P y hp hy => ?_⟩
  have e := (abs_le.mp (h P y hp hy)).1
  refine le_trans (by linarith only [e] :
    log (log y)-log (log P)-C ≤ ∑ p ∈ primes y \ primes P, 1/(p:ℝ))
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
  intro p hg
  obtain ⟨a,b⟩ := mem_sdiff.mp hg
  refine mem_filter.mpr ⟨a,le_of_not_ge ?_⟩
  exact fun hle => b ((primes_mem (by linarith : 0 ≤ P)).mpr ⟨(mem_filter.mp a).2,hle⟩)

end
end AffineElliott
end
