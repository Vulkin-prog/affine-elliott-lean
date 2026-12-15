module

public import AffineElliott.Decode

/-! # Reindexing the sampled rows recovers a truncated correlation exactly -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s C Q M N l r i d : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f ω : ℕ → ℂ} {F ψ : Fin s → ℕ → ℂ}

/-- All observed integers stay in the prescribed prefix. -/
def SampleRange (h : Fin s → ℤ) (C N l r : ℕ) :=
  ∀ n ∈ Ioc l r, (1 ≤ n ∧ n ≤ C*N) ∧
    ∀ j, 1 ≤ translateN (h j) n ∧ translateN (h j) n ≤ C*N

/-- The finite list of exact dilation relations used by a sample. -/
def ExactAt (A : Finset ℕ) (f ω : ℕ → ℂ) :=
  ∀ d ∈ A, ‖ω d‖ = 1 ∧ ∀ n, 0 < n → f (d*n) = ω d * f n

/-- Width multiplier for the sampled windows. -/
def sampleWidth (C Q : ℕ) := 2*C*Q

/-- A common upper bound on the positive positions reached by all queries. -/
def sampleCap (C Q : ℕ) := (4*C+1)*Q

theorem sample_position {n : ℕ} (h₁ : Q ≤ d) (h₂ : d < 2*Q) (hi : i < Q)
    (hn : 1 ≤ n ∧ n ≤ C*N) :
    d*n-i ∈ Ioc 0 (sampleWidth C Q * N) ∧ d*n-i+i = d*n := by
  have h₃ : i < d*n := (hi.trans_le h₁).trans_le (Nat.le_mul_of_pos_right d hn.1)
  have h₄ : d*n ≤ sampleWidth C Q * N := calc
    _ ≤ 2*Q*(C*N) := Nat.mul_le_mul h₂.le hn.2
    _ = _ := by unfold sampleWidth; ring
  rw [mem_Ioc]
  omega

/-- The sum retained after discarding atypical multiplicities. -/
def retained (h : Fin s → ℤ) (A : Finset ℕ) (U V : ℝ) (l r : ℕ) (g : ℕ → ℂ) :=
  ∑ d ∈ A, ∑ n ∈ Ioc l r, if fullCount h A U V d n then g n else 0

theorem query_reindex (hQ : 0 < Q) (h₁ : Q ≤ d) (h₂ : d < 2*Q)
    (hi : i < Q) (hr : SampleRange h C N l r) (g : ℕ → ℂ) :
    (∑ x ∈ Ioc 0 (sampleWidth C Q * N) with
      d ∣ x+i ∧ (x+i)/d ∈ Ioc l r ∧ admissibleCount A U V (x+i), g x) =
    ∑ n ∈ Ioc l r with admissibleCount A U V (d*n), g (d*n-i) := by
  have hd := hQ.trans_le h₁
  symm
  refine sum_bij' (fun n _ => d*n-i) (fun x _ => (x+i)/d) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro n hn
    obtain ⟨hn',ha⟩ := mem_filter.mp hn
    obtain ⟨hp,he⟩ := sample_position h₁ h₂ hi (hr n hn').1
    refine mem_filter.mpr ⟨hp,?_⟩
    rw [he,Nat.mul_div_cancel_left n hd]
    exact ⟨dvd_mul_right _ _,hn',ha⟩
  · intro x hx
    obtain ⟨_,hdv,hm,ha⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,by rwa [Nat.mul_div_cancel' hdv]⟩
  · intro n hn
    rw [(sample_position h₁ h₂ hi (hr n (mem_filter.mp hn).1).1).2,Nat.mul_div_cancel_left n hd]
  · intro x hx
    rw [Nat.mul_div_cancel' (mem_filter.mp hx).2.1,Nat.add_sub_cancel]

theorem extract_row (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hh : ∀ j, (h j).natAbs ≤ C) (hi : i < Q) (hr : SampleRange h C N l r)
    (hf : ExactAt A f ω) (hF : ∀ j, ExactAt A (F j) (ψ j)) (U V : ℝ) (w : ℕ → ℂ) :
    (∑ x ∈ Ioc 0 (sampleWidth C Q * N), f (x+i) *
      readRow (queries A U V l r x i) (sites h C Q i)
        (coefficient w (jointPhase ω ψ) x i) (letters A U V F x)) =
      retained h A U V l r (shiftEntry h f F w) := by
  unfold readRow queries retained
  simp_rw [mul_sum,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨h₁,h₂⟩ := hA d hd
  have hd' := hQ.trans_le h₁
  rw [← sum_filter,query_reindex hQ h₁ h₂ hi hr,sum_filter]
  apply sum_congr rfl
  intro n hn
  obtain ⟨h0,hs⟩ := hr n hn
  have he := (sample_position h₁ h₂ hi h0).2
  by_cases hc : admissibleCount A U V (d*n)
  · rw [ite_eq_left hc]
    exact decode hh hi h₂ hd' he (fun j => (hs j).1) hc
      (hf d hd).1 (fun j => (hF j d hd).1) ((hf d hd).2 n h0.1)
      (fun j => (hF j d hd).2 _ (hs j).1) w
  · rw [ite_eq_right hc,ite_eq_right (fun h => hc h.1)]

theorem extract_all (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (hh : ∀ j, (h j).natAbs ≤ C) (hr : SampleRange h C N l r)
    (hf : ExactAt A f ω) (hF : ∀ j, ExactAt A (F j) (ψ j)) (U V : ℝ) (w : ℕ → ℂ) :
    (∑ x ∈ Ioc 0 (sampleWidth C Q * N), ∑ i ∈ range Q, (f (x+i) *
      readRow (queries A U V l r x i) (sites h C Q i)
        (coefficient w (jointPhase ω ψ) x i) (letters A U V F x)).re) =
      Q * (retained h A U V l r (shiftEntry h f F w)).re := by
  rw [sum_comm]
  conv_rhs => rw [← nsmul_eq_mul,← card_range Q,← sum_const]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← Complex.re_sum,extract_row hQ hA hh (mem_range.mp hi) hr hf hF]

end
end AffineElliott
end
