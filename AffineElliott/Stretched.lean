module

public import AffineElliott.PaceDiagonal

/-! # A stretched exponential terminal bound in all dimensions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Levels (Word)
open Chowla.Direct (Geometry Grid NativeWord)
open ErdosGRH
variable {a b B C : ℝ} {j s d k m u h : ℕ} {p q : ℝ} {D : Scene}
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E β : ℝ}

/-- The unrestricted estimate with an exponent uniform over the entire
terminal range, including a fresh choice of geometry at each start. -/
theorem terminal_stretched (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m ((log P)^δ) ≤ 1/exp ((log P)^δ) := by
  let M (i : ℕ) (p : ℝ) := ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
    maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m p ≤ 1/exp p
  have hz := hn.large hs.1
  have hm : ∀ᶠ i in atTop, ∀ p q : ℝ, p ≤ q → M i q → M i p := by
    filter_upwards [hz.eventually_ge_atTop 0] with i hi
    intro p q hp hq P Q l S w
    refine (maximal_mono (D:=⟨σ i,Z i,P,Q,l,S,j⟩) hi hp s m).trans ?_
    exact (hq P Q l S w).trans (one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr hp))
  have he : ∀ G : Pace, ∀ᶠ i in atTop, M i (@tempo G (Z i)) := by
    intro G
    exact terminal_flexible hGRH hs hn ha hb hB hC j s m
  obtain ⟨δ,hδ,hδ',h⟩ := extract_exponent hz M hm he
  refine ⟨δ/2,by positivity,by linarith,?_⟩
  filter_upwards [h,hm,to_window hs.1 hn ha hb hB C,
    (Chowla.Ladder.R_tendsto.comp hz).eventually_ge_atTop 2] with i hi hmono hw hr
  intro P Q l S w
  change 2 ≤ R (Z i) at hr
  have hu := hw P Q l S w
  have hp : 0 ≤ log P := log_nonneg (by exact_mod_cast
    (show 1 ≤ P by have := hu.posP; omega))
  have hp' : log P ≤ (R (Z i))^2 := by nlinarith [hu.upperP]
  have ht : (log P)^(δ/2) ≤ R (Z i)^δ := by
    apply le_trans (rpow_le_rpow hp hp' (half_pos hδ).le)
    rw [← Real.rpow_two,← rpow_mul (by linarith : 0 ≤ R (Z i)),
      show 2*(δ/2) = δ by ring]
  exact hmono _ _ ht hi P Q l S w

end LastBlock

end
end AffineElliott
end
