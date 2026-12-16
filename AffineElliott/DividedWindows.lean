module

public import AffineElliott.PowerWindows
public import Mathlib.Algebra.Order.Floor.Div

/-! # Transport of integer windows under a prime dilation -/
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

/-- Clamp the new start at the lower endpoint of the new dyad. -/
def dividedStart (x : ℝ) (p u : ℕ) := max ⌈x/p⌉₊ (u/p)

def dividedLength (h p : ℕ) := h/p + 2

theorem divided_mem (hp : 0 < p) (hx : (p:ℝ) ≤ x) (hu : u ∈ starts x) :
    dividedStart x p u ∈ starts (x/p) := by
  obtain ⟨h₁,h₂⟩ := mem_starts.mp hu
  have hp' : (0:ℝ) < p := by positivity
  have he : 1 ≤ x/(p:ℝ) := (one_le_div hp').mpr hx
  rw [mem_starts,dividedStart,Nat.cast_max]
  refine ⟨(Nat.le_ceil _).trans (le_max_left ..),max_lt ?_ ?_⟩
  · linarith [Nat.ceil_lt_add_one (zero_le_one.trans he)]
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hp').mpr
  exact lt_of_le_of_lt (by exact_mod_cast Nat.div_mul_le_self u p) h₂

theorem divided_bounds (hp : 0 < p) (hu : u ∈ starts x) :
    u/p ≤ dividedStart x p u ∧ dividedStart x p u ≤ u/p+1 := by
  have ht := (mem_starts.mp hu).1
  refine ⟨le_max_right ..,max_le (Nat.ceil_le.mpr ?_) (Nat.le_succ _)⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < p)).mpr
  have hl : u < (u/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  exact ht.trans (by exact_mod_cast hl.le)

theorem divided_cut (hp : 0 < p) (hu : u ∈ starts x) (hl : u ≤ l) (hr : r ≤ u+h) :
    dividedStart x p u ≤ l ⌈/⌉ p ∧ r ⌈/⌉ p ≤ dividedStart x p u + dividedLength h p := by
  have hl' : l ≤ p * (l ⌈/⌉ p) := (ceilDiv_le_iff_le_mul hp).mp le_rfl
  have hl₁ : u ≤ (l ⌈/⌉ p)*p := by rw [mul_comm]; exact hl.trans hl'
  constructor
  · apply max_le
    · apply Nat.ceil_le.mpr
      rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
      exact (mem_starts.mp hu).1.trans (by exact_mod_cast hl₁)
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
    omega
  apply (ceilDiv_le_iff_le_mul hp).mpr
  have h₁ : u < (u/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have h₂ : h < (h/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  refine hr.trans ((add_le_add h₁.le h₂.le).trans ?_)
  rw [← add_mul,mul_comm p]
  exact Nat.mul_le_mul_right _ (by have := (divided_bounds hp hu).1; unfold dividedLength; omega)

theorem divided_fibre (hp : 0 < p) (x : ℝ) (v : ℕ) :
    #{u ∈ starts x | dividedStart x p u = v} ≤ 2*p := by
  have hsub : {u ∈ starts x | dividedStart x p u = v} ⊆ Ico (v*p-p) (v*p+p) := by
    intro u hu
    obtain ⟨hu',rfl⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂⟩ := divided_bounds hp hu'
    have h₃ := Nat.mul_le_mul_right p h₂
    rw [add_mul,one_mul] at h₃
    have h₄ := Nat.mul_le_mul_right p h₁
    have h₅ : u < (u/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [add_mul,one_mul] at h₅
    rw [mem_Ico]
    have := Nat.div_mul_le_self u p
    omega
  refine (card_le_card hsub).trans ?_
  rw [Nat.card_Ico]
  omega

theorem divided_sum (hp : 0 < p) (hx : (p:ℝ) ≤ x)
    (f : ℕ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ u ∈ starts x, f (dividedStart x p u) ≤ 2*p*∑ v ∈ starts (x/p), f v := by
  rw [← sum_fiberwise_of_maps_to (fun _ hu => divided_mem hp hx hu),mul_sum]
  refine sum_le_sum fun v _ => ?_
  trans ∑ _u ∈ starts x with dividedStart x p _u = v, f v
  · exact le_of_eq (sum_congr rfl fun u hu => congrArg f (mem_filter.mp hu).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast divided_fibre hp x v) (hf v)

end LastBlock

end
end AffineElliott
end
