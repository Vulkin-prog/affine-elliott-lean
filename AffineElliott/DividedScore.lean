module

public import AffineElliott.DividedOrbits

/-! # Removing one small-prime mark from a block sum -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal
open Chowla.Levels (Word)
open Chowla.Direct (Geometry)
variable {x : ℝ} {u p h v r l n : ℕ}

open Chowla.Levels.Band (F mark ν mass mark_mul F_succ)
open Chowla.MarkedGraph (score Supported)
variable {S U : Finset ℕ} {f : Word} {j : ℕ}

theorem sum_multiples (hp : 0 < p) (hu : u ∈ starts x) (hf : Supported u h f)
    (g : ℕ → ℂ) :
    ∑ n ∈ Ico u (u+h), (if p ∣ n then g (n/p) else 0) * f n =
    ∑ v ∈ Ico (dividedStart x p u) (dividedStart x p u + dividedLength h p),
      g v * f (p*v) := by
  simp only [ite_mul,zero_mul,← sum_filter]
  have h₁ := divided_cut (l:=u) (r:=u+h) hp hu le_rfl le_rfl
  trans ∑ v ∈ Ico (u ⌈/⌉ p) ((u+h) ⌈/⌉ p), g v * f (p*v)
  · apply sum_bij' (fun n _ => n/p) (fun v _ => p*v)
    · intro n hn
      obtain ⟨ha,hb⟩ := mem_filter.mp hn
      rwa [mem_divided_iff hp,Nat.mul_div_cancel' hb]
    · intro v hv
      exact mem_filter.mpr ⟨(mem_divided_iff hp).mp hv,dvd_mul_right _ _⟩
    · intro n hn
      exact Nat.mul_div_cancel' (mem_filter.mp hn).2
    · intro v _
      exact Nat.mul_div_cancel_left v hp
    intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
  refine sum_subset (Ico_subset_Ico h₁.1 h₁.2) ?_
  intro v _ hv
  have hzero : f (p*v) = 0 := by
    by_contra hh
    exact hv ((mem_divided_iff hp).mpr (mem_Ico.mpr (hf _ hh)))
  rw [hzero,mul_zero]

/-- The unit phase depends on the extracted prime alone. -/
theorem peel_score (σ : Signal) (hs : ∀ p ∈ S, Nat.Prime p)
    (ht : ∀ q ∈ U, Nat.Prime q) (hd : Disjoint S U)
    (ha : @Chowla.Acts σ S) (hu : u ∈ starts x) (hf : Supported u h f) :
    @score σ S U (j+1) h u f = ∑ p ∈ S, @rot σ p * (mass S:ℂ)⁻¹ *
      @score σ S U j (dividedLength h p) (dividedStart x p u) (fun n => f (p*n)) := by
  let _ : Signal := σ
  unfold score
  simp_rw [F_succ ha hs (fun p hp => mark_mul hs ht hd hp), sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_multiples (hs p hp).pos hu hf (fun v => rot p * (mass S:ℂ)⁻¹ * F S (mark U) j v),mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..

end LastBlock

end
end AffineElliott
end
