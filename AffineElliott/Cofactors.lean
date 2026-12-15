module

public import AffineElliott.SmallPart

/-! # Exact regrouping by the full rough cofactor -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {N n m d : ℕ} {y : ℝ}

/-- The rough integers up to N, including one as soon as N is positive. -/
def largeParts (y : ℝ) (N : ℕ) := (Ioc 0 N).filter fun n => smooth y n = 1

/-- The smooth integers up to N. -/
def smallParts (y : ℝ) (N : ℕ) := (Ioc 0 N).filter fun n => smooth y n = n

theorem mem_large : d ∈ largeParts y N ↔ (0 < d ∧ d ≤ N) ∧ smooth y d = 1 := by
  simp only [largeParts,mem_filter,mem_Ioc]

theorem mem_small : n ∈ smallParts y N ↔ (0 < n ∧ n ≤ N) ∧ smooth y n = n := by
  simp only [smallParts,mem_filter,mem_Ioc]

theorem parts_pair (hd : 0 < d) (hn : 0 < n) (h : smooth y d = 1) (k : smooth y n = n) :
    rough y (d*n) = d ∧ smooth y (d*n) = n := by
  rw [rough_mul _ hd hn,rough_of_large hd h,rough_of_small hn k,mul_one,
    smooth_mul _ hd hn,h,k,one_mul]
  exact ⟨rfl,rfl⟩

/-- A hyperbola identity, with no growth or multiplicativity assumptions. -/
theorem cofactor_sum {E : Type*} [AddCommMonoid E] (y : ℝ) (N : ℕ) (F : ℕ → ℕ → E) :
    ∑ n ∈ Ioc 0 N, F (rough y n) (smooth y n) =
      ∑ d ∈ largeParts y N, ∑ u ∈ smallParts y (N/d), F d u := by
  let S := (largeParts y N).sigma fun d => smallParts y (N/d)
  have aux (a : Σ _ : ℕ, ℕ) (ha : a ∈ S) :
      a.1 * a.2 ∈ Ioc 0 N ∧ rough y (a.1*a.2) = a.1 ∧ smooth y (a.1*a.2) = a.2 := by
    obtain ⟨h,k⟩ := mem_sigma.mp ha
    obtain ⟨⟨hd,_⟩,h₁⟩ := mem_large.mp h
    obtain ⟨⟨hn,he⟩,h₂⟩ := mem_small.mp k
    exact ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hn,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp he⟩,
      parts_pair hd hn h₁ h₂⟩
  symm
  rw [sum_sigma']
  refine sum_bij (fun a _ => a.1 * a.2) (fun a ha => (aux a ha).1) ?_ ?_ ?_
  · intro a ha b hb e
    have h := (aux a ha).2
    rw [e,(aux b hb).2.1,(aux b hb).2.2] at h
    obtain ⟨a₁,a₂⟩ := a
    obtain ⟨b₁,b₂⟩ := b
    simp only at h
    rw [h.1,h.2]
  · intro n hn
    obtain ⟨h,l⟩ := mem_Ioc.mp hn
    obtain ⟨hs,hr⟩ := parts_pos y h
    have he : rough y n * smooth y n = n := (mul_comm _ _).trans (parts_mul _ h)
    refine ⟨⟨rough y n,smooth y n⟩,mem_sigma.mpr ⟨mem_large.mpr
      ⟨⟨hr,(Nat.le_of_dvd h ⟨_,he.symm⟩).trans l⟩,smooth_rough y h⟩,mem_small.mpr ?_⟩,he⟩
    exact ⟨⟨hs,(Nat.le_div_iff_mul_le hr).mpr ((parts_mul y h).le.trans l)⟩,
      (smooth_smooth _ _ h).trans (by rw [min_self])⟩
  · intro a ha
    rw [(aux a ha).2.1,(aux a ha).2.2]

theorem group_marked (y : ℝ) (f B w : ℕ → ℂ) (N : ℕ)
    (hw : ∀ n m, 0 < n → 0 < m → w (n*m) = w n * w m) :
    ∑ n ∈ Ioc 0 N, marked y f B n * w n =
      ∑ d ∈ largeParts y N, B d * w d * ∑ u ∈ smallParts y (N/d), f u * w u := by
  apply Eq.trans _ (cofactor_sum y N (fun d u => B d * w d * (f u * w u)) |>.trans
    (sum_congr rfl fun d _ => (mul_sum _ _ _).symm))
  refine sum_congr rfl fun n hn => ?_
  have h := (mem_Ioc.mp hn).1
  have hm := hw _ _ (parts_pos y h).1 (parts_pos y h).2
  rw [parts_mul _ h] at hm
  simp only [marked,positivePart,ite_eq_right h.ne',hm]
  ring

theorem sum_cofactors (y : ℝ) (N : ℕ) :
    ∑ d ∈ largeParts y N, ((smallParts y (N/d)).card:ℝ) = N := by
  simpa using (cofactor_sum y N (fun _ _ => (1:ℝ))).symm

end
end AffineElliott
end
