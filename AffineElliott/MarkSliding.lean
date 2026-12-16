module

public import AffineElliott.MarkStability
public import AffineElliott.MalcevPower

/-! # From first moments to sliding maximal sums -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
namespace Rounding
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (primes mem_primes)
variable {P U P' U' : Finset ℕ} {j m k a b N : ℕ} {f g : ℕ → ℝ} {A B : ℝ}

open Chowla.Terminal Chowla.MarkedGraph
open Chowla.Levels (Word)
variable {z T T' : ℝ} {h r u : ℕ}

theorem Mean.slide (hf : Mean f A) (hz : 1 ≤ z) (hr : (r:ℝ) ≤ z) :
    ∑ u ∈ starts z, ∑ n ∈ Ico u (u+r), |f n| ≤ 4*A*z*r := by
  simp_rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  rw [sum_comm]
  have hpos (u : ℕ) (hu : u ∈ starts z) : 1 ≤ u := by
    exact_mod_cast hz.trans (mem_starts.mp hu).1
  calc
    _ ≤ ∑ _ ∈ range r, ∑ n ∈ range ⌈3*z⌉₊, |f (n+1)| := by
      refine sum_le_sum fun i hi => ?_
      have hi' : (i:ℝ) < z := (Nat.cast_lt.mpr (mem_range.mp hi)).trans_le hr
      refine sum_le_sum_of_injOn (fun u => u+i-1) ?_ (image_subset_iff.mpr ?_) ?_
        (fun _ _ _ => abs_nonneg _)
      · intro u hu v hv he
        have := hpos u hu
        have := hpos v hv
        dsimp at he
        omega
      · intro u hu
        have hx : (u:ℝ) + i < 3*z := by linarith [(mem_starts.mp hu).2]
        have he : u+i < ⌈3*z⌉₊ := by exact_mod_cast (show ((u+i:ℕ):ℝ) < ⌈3*z⌉₊ from
          (by push_cast;exact hx.trans_le (Nat.le_ceil _)))
        exact mem_range.mpr (by omega)
      intro u hu
      have := hpos u hu
      rw [Nat.sub_add_cancel (by omega)]
    _ ≤ ∑ _ ∈ range r, 4*A*z := by
      refine sum_le_sum fun _ _ => (hf _).trans ?_
      have h : (⌈3*z⌉₊:ℝ) ≤ 4*z := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 3*z by linarith)]
      exact (mul_le_mul_of_nonneg_left h hf.nonneg).trans_eq (by ring)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem score_extend (σ : Signal) (P U : Finset ℕ) (j : ℕ) {w : Word} (hw : Supported u h w)
    (hr : h ≤ r) : @score σ P U j h u w = @score σ P U j r u w := by
  apply sum_subset (Ico_subset_Ico le_rfl (Nat.add_le_add_left hr _))
  intro n _ hn
  have ht : w n = 0 := by
    by_contra he
    exact hn (mem_Ico.mpr (hw n he))
  rw [ht,mul_zero]

theorem score_change (σ : Signal) (P U P' U' : Finset ℕ) (j r u : ℕ) {w : Word}
    (hw : UnitTest w) :
    ‖@score σ P U j r u w‖ ≤ ‖@score σ P' U' j r u w‖ +
      ∑ n ∈ Ico u (u+r), |joint P U j n - joint P' U' j n| := by
  let _ : Signal := σ
  have eq (P U : Finset ℕ) (n : ℕ) :
      F P (mark U) j n = signalAt n * (joint P U j n:ℂ) := by
    simp only [joint,F,Complex.ofReal_mul]; ring
  rw [←sub_le_iff_le_add']
  refine (norm_sub_norm_le _ _).trans ?_
  rw [score,score,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [eq,eq,←sub_mul,←mul_sub,←Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (hw n)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (signalAt_bound n))

end Rounding
end LastBlock

end
end AffineElliott
end
