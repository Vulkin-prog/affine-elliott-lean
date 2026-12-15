module

public import AffineElliott.ShortPeriods
public import AffineElliott.FiniteMean

/-! # Transfer of the simultaneous cut to complete residues -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k D M Q N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {q : Fin k → ℕ}
  {χ : (i : Fin k) → DirichletCharacter ℂ (q i)} {F : Fin k → ℕ → ℂ} {w : ℕ → ℂ}
  {z r ε : ℝ} {c : ℂ}

/-- Convergence on all sufficiently divisible sample lengths. -/
def ResidueMean (a : Fin k → ℕ) (b : Fin k → ℤ)
    (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ) (c : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, 0 < P ∧ ∀ N : ℕ, formSize a b ≤ N → P ∣ N →
    ‖c - dyadicAverage a b N w F‖ ≤ ε

theorem stable_finiteMean_residue (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, StableAt Q (F i)) : ResidueMean a b w F (finiteMean a b M Q w F) := by
  intro ε he
  obtain ⟨J,hJ⟩ := (capCost_small a b (half_pos he)).exists
  refine ⟨_,capPeriod_pos hM hQ J,fun N hN hd => ?_⟩
  have h := stable_finiteMean_error ha hM hQ hw hF J
  rw [norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h (stable_block_sample ha hM hQ hw hF J hN hd)).trans (by linarith))

theorem finiteMean_residue (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, BasedOn Q (F i)) : ResidueMean a b w F (finiteMean a b M Q w F) :=
  stable_finiteMean_residue ha hM hQ hw (fun i => (hF i).stableAt)

theorem cutMean_sample (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ i, 0 < q i) (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ)
    (D : ℕ) (hn : formSize a b ≤ N) (hd : ∀ d ∈ cutBox k D, cutPeriod M q d ∣ N) :
    joint a b (fun i => charCut (χ i) D (F i)) w (Ico N (N+N)) =
      cutMean a b M w χ F D * (N:ℂ) := by
  have hl := lin_in_scale ha (Nat.cast_le.mpr hn) (natural_scale N)
  have h := cut_expand hM hq w (fun _ => 1) χ F D
    (fun n h i => (mem_Ioc.mp (hl n h i)).1)
  simp only [mul_one] at h
  rw [h,cutMean,sum_mul]
  refine sum_congr rfl fun d h => ?_
  rw [cycle_Ico (cutTest_weight a b hw χ h).1 (cutPeriod_pos hM hq h) N (hd d h)]
  ring

theorem residue_cut (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ i, 0 < q i) (hf : ∀ i, MatchesAbove (χ i) (F i) z)
    (hr : 0 ≤ r) (ht : r*k * log z ≤ 1/4) (hz : 0 ≤ z) (hD : 0 < D)
    (hc : ResidueMean a b w F c) :
    ‖c - cutMean a b M w χ F D‖ ≤ cutCost a b z r D := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨P,hP,h⟩ := hc ε he
  let H := ∏ d ∈ cutBox k D, cutPeriod M q d
  let N := P*H*formSize a b
  have hp : 0 < H := prod_pos fun d hd => cutPeriod_pos hM hq hd
  have hn : formSize a b ≤ N := Nat.le_mul_of_pos_left _ (Nat.mul_pos hP hp)
  have hn₀ := (formSize_pos a b).trans_le hn
  have hd (d) (e : d ∈ cutBox k D) : cutPeriod M q d ∣ N :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_prod_of_mem _ e) _) _
  have hu := cut_joint ha (Nat.cast_le.mpr hn) (natural_scale N) hw.2 hf hr ht hz hD
  rw [cutMean_sample ha hM hw hq χ F D hn hd] at hu
  apply (norm_sub_le_norm_sub_add_norm_sub _ (dyadicAverage a b N w F) _).trans
  rw [add_comm]
  apply add_le_add _ (h N hn (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  rw [dyadicAverage,div_sub' (Nat.cast_ne_zero.mpr hn₀.ne'),mul_comm (N:ℂ),norm_div,Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr hn₀)]
  exact hu

end
end AffineElliott
end
