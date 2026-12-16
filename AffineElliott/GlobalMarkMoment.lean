module

public import Chowla.PeriodicTwists.Second

/-! # Whole-segment mean square with no sliding discrepancy -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.PeriodicTwists Chowla.MarkedArithmetic Chowla.Levels
open Chowla.Levels.Band (ν)
variable {P : Finset ℕ} {L Y H : ℝ} {j : ℕ}

/-- An explicit permissible rms charge for j ordered marks, including repeats. -/
def markRoot (H : ℝ) (j : ℕ) := (H*(2+2*(j:ℝ)))^j

theorem mark_root (hP : BandBounds P L Y H) (j M : ℕ) :
    ∑ n ∈ Ico 1 M, (ν P j n)^2 ≤ (M:ℝ)*(markRoot H j)^2 := by
  cases M with
  | zero => simp
  | succ M =>
    rw [Ico_add_one_right_eq_Icc]
    simpa only [ρ_repeat,Fintype.card_fin,markRoot,Nat.cast_succ] using
      second_segment (hP.repeat j) M

end LastBlock

end
end AffineElliott
end
