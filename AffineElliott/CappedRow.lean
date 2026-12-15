module

public import AffineElliott.BandSwitch

/-! # Periodic truncation after removing the large-prime band -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M W J : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {s : Fin k → GeneralSite} {c : Fin k → Candidate} {Y α : ℝ}

def capAmplitude (Y α : ℝ) (W : ℕ) (s : Fin k → GeneralSite) (c : Fin k → Candidate) :=
  ampProduct Y α s c * ∏ j, siteScalar (s j) (c j) W (splitScale Y α)

def capProfile (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (n : ℕ) :=
  capAmplitude Y α W s c * capRow a b M W J s c w n *
    wave (logPhase a b (fun j => (c j).t)) n

theorem capAmplitude_bound (hu : ‖ampProduct Y α s c‖ ≤ 1) (W : ℕ) :
    ‖capAmplitude Y α W s c‖ ≤ 1 := by
  rw [capAmplitude,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    (prod_unit_bound fun _ _ => siteScalar_bound _ _ _ _)

theorem capProfile_bound (hu : ‖ampProduct Y α s c‖ ≤ 1) (hw : Weight M w)
    (hq : ∀ j, (c j).q ≤ W) (a : Fin k → ℕ) (b : Fin k → ℤ) (J n : ℕ) :
    ‖capProfile a b Y α M W J s c w n‖ ≤ 1 := by
  rw [capProfile,norm_mul,wave_norm,mul_one,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (capAmplitude_bound hu W)).trans
    ((capRow_weight a b J (s:=s) hw hq).2 _)

theorem reducedRow_exact (Y α : ℝ) (W : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ)
    {n : ℕ} (hn : ∀ j, 0 < lin (a j) (b j) n) :
    reducedRow a b Y α W s c w n =
      capAmplitude Y α W s c * (w n * ∏ j, positivePart ((s j).finitePart (c j) W)
        (lin (a j) (b j) n)) * wave (logPhase a b (fun j => (c j).t)) n := by
  rw [reducedRow,capAmplitude,siteRow,logWave_integer _ hn]
  have he : ∀ j, siteKernel (s j) (c j) W (lin (a j) (b j) n) =
      positivePart ((s j).finitePart (c j) W) (lin (a j) (b j) n) *
        arch (c j).t (lin (a j) (b j) n) := by
    intro j
    rw [siteKernel,positivePart,positivePart,ite_eq_right (hn j).ne',ite_eq_right (hn j).ne',
      GeneralSite.assemble]
  simp only [reducedKernel, he, prod_mul_distrib]
  ring

theorem capProfile_error (ha : Forms a b) (hx : (formSize a b : ℝ) ≤ Y) (hM : 0 < M)
    (hu : ‖ampProduct Y α s c‖ ≤ 1) (hw : Weight M w) (hq : ∀ j, (c j).q ≤ W) (J : ℕ)
    {I : Finset ℕ} (hI : InScale Y I) :
    ∑ n ∈ I, ‖reducedRow a b Y α W s c w n - capProfile a b Y α M W J s c w n‖ ≤
      capCost a b J * Y := by
  let F := fun j => cappedSite (s j) (c j) W J
  let G := fun j => positivePart ((s j).finitePart (c j) W)
  have hf (j) : Weight (capPeriod M W.factorial J) (F j) :=
    ((s j).factorial_stable (hq j)).weight W.factorial_pos J M
  have hp := lin_in_scale ha hx hI
  let N := ⌊(formSize a b:ℝ)*Y⌋₊
  calc
    _ ≤ ∑ n ∈ I, ∑ j, ‖F j (lin (a j) (b j) n) - G j (lin (a j) (b j) n)‖ := by
      refine sum_le_sum fun n hn => ?_
      have hh := fun j => (mem_Ioc.mp (hp n hn j)).1
      rw [norm_sub_rev, reducedRow_exact _ _ _ _ _ _ hh,capProfile,capRow,
        periodicProduct_eq (capPeriod_pos hM W.factorial_pos J)
          (F:=F) (fun j => (hf j).1) _ hh, ← sub_mul, norm_mul, wave_norm, mul_one,
        ← mul_sub, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (capAmplitude_bound hu W)).trans
      rw [← mul_sub,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
      exact prod_change _ (fun j _ => (hf j).2 _)
        (fun j _ => positivePart_bound ((s j).finite_disk _ _).2.1 _)
    _ ≤ ∑ _j : Fin k, 2*(N:ℝ)/(2:ℝ)^J := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => (lin_sum_le (u:=fun n => ‖F j n - G j n‖)
        (ha.2.1 j) (fun n hn => hp n hn j) (fun _ _ => norm_nonneg _)).trans
        (((s j).factorial_stable (hq j)).loss W.factorial_pos J N)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,capCost]
      have hy := (Nat.cast_nonneg _).trans hx
      have hn : (N:ℝ) ≤ (formSize a b:ℝ)*Y := Nat.floor_le (by positivity)
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (2:ℝ)^J))
          (Nat.cast_nonneg k)).trans_eq
      ring

end
end AffineElliott
end
