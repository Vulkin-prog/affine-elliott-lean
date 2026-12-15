module

public import AffineElliott.CharExpansion

/-! # Short periodic approximations and their pointwise majorants -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {q n d D : ℕ} {χ : DirichletCharacter ℂ q} {f : ℕ → ℂ} {z : ℝ}

def quotientTest (χ : DirichletCharacter ℂ q) (d n : ℕ) :=
  if d ∣ n then χ (n/d : ℕ) else 0

def charCut (χ : DirichletCharacter ℂ q) (D : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ d ∈ Ioc 0 D, charCoeff χ f d * quotientTest χ d n

theorem quotient_weight (χ : DirichletCharacter ℂ q) (hd : 0 < d) :
    Weight (d*q) (quotientTest χ d) := by
  constructor
  · intro n
    simp [quotientTest,Nat.dvd_add_left (dvd_mul_right d q),Nat.add_mul_div_left n q hd]
  · intro n
    unfold quotientTest
    split
    · exact χ.norm_le_one _
    · simp

theorem divisorCount_ge (hn : 0 < n) : 1 ≤ divisorCount n := by
  have h : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
  unfold divisorCount
  exact_mod_cast h

theorem divisorCount_mono (hn : 0 < n) (hd : d ∣ n) : divisorCount d ≤ divisorCount n :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd))

theorem divisorCount_le (n : ℕ) : divisorCount n ≤ n := by
  have hs : n.divisors ⊆ Ioc 0 n :=
    fun _ hd => mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.divisor_le hd⟩
  exact Nat.cast_le.mpr (by simpa using card_le_card hs)

theorem coeff_mass (χ : DirichletCharacter ℂ q) (hf : MultiplicativeDisk f) (D : ℕ) :
    ∑ d ∈ Ioc 0 D, ‖charCoeff χ f d‖ ≤ (D:ℝ)^2 := by
  refine (sum_le_card_nsmul _ _ (D:ℝ) ?_).trans_eq (by simp [nsmul_eq_mul,sq])
  exact fun d hd => (coeff_norm χ hf d).trans
    ((divisorCount_le d).trans (Nat.cast_le.mpr (mem_Ioc.mp hd).2))

theorem supported_divisor (hf : MatchesAbove χ f z) (hn : 0 < n) (hd : d ∣ n)
    (he : charCoeff χ f d ≠ 0) : d ∣ smooth z n := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have h := smooth_mul z hp (Nat.div_pos (Nat.le_of_dvd hn hd) hp)
  rw [Nat.mul_div_cancel' hd,coeff_smooth hf hp he] at h
  exact ⟨_,h⟩

theorem charCut_divisors (hf : MatchesAbove χ f z) (hn : 0 < n) (D : ℕ) :
    charCut χ D f n =
      ∑ d ∈ (smooth z n).divisors with d ≤ D, charCoeff χ f d * χ (n/d : ℕ) := by
  have hs : ((smooth z n).divisors.filter (· ≤ D)) ⊆ Ioc 0 D := fun d hd =>
    mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
  rw [charCut,← sum_subset hs]
  · refine sum_congr rfl fun d hd => ?_
    rw [quotientTest,ite_eq_left
      ((Nat.mem_divisors.mp (mem_filter.mp hd).1).1.trans (smooth_dvd hn z))]
  · intro d hd h
    by_cases he : d ∣ n
    · have hu : charCoeff χ f d = 0 := by
        by_contra h'
        exact h (mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨supported_divisor hf hn he h',(parts_pos z hn).1.ne'⟩,(mem_Ioc.mp hd).2⟩)
      rw [hu,zero_mul]
    simp [quotientTest,he]

theorem charCut_exact (hf : MatchesAbove χ f z) (hn : 0 < n) (h : smooth z n ≤ D) :
    charCut χ D f n = f n := by
  rw [charCut_divisors hf hn,filter_true_of_mem (fun _ hd => (Nat.divisor_le hd).trans h),
    ← char_expand χ f hn]
  refine sum_subset (Nat.divisors_subset_of_dvd hn.ne' (smooth_dvd hn z)) ?_
  intro d hd e
  have hu : charCoeff χ f d = 0 := by
    by_contra he
    exact e (Nat.mem_divisors.mpr ⟨supported_divisor hf hn (Nat.mem_divisors.mp hd).1 he,
      (parts_pos z hn).1.ne'⟩)
  rw [hu,zero_mul]

theorem charCut_norm (hf : MatchesAbove χ f z) (hn : 0 < n) (D : ℕ) :
    ‖charCut χ D f n‖ ≤ divisorCount (smooth z n)^2 := by
  rw [charCut_divisors hf hn]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans
  refine (sum_le_card_nsmul _ _ (divisorCount (smooth z n)) ?_).trans_eq
    (by simp [nsmul_eq_mul,sq,divisorCount])
  intro d hd
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
    ((coeff_norm χ hf.1 d).trans (divisorCount_mono (parts_pos z hn).1 (Nat.mem_divisors.mp hd).1))

end
end AffineElliott
end
