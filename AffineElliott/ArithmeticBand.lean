module

public import AffineElliott.DigitSeparation

/-! # Approximation of the arithmetic factor by a capped period and independent prime means -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M W J N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {s : Fin k → GeneralSite} {c : Fin k → Candidate} {z : ℝ}

def capMean (a : Fin k → ℕ) (b : Fin k → ℤ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  cycle (capPeriod M W.factorial J) (capRow a b M W J s c w)

def siteRatio (s : Fin k → GeneralSite) (c : Fin k → Candidate) (j : Fin k) :=
  ratio (s j).f (c j).H

def capBandCost (a : Fin k → ℕ) (b : Fin k → ℤ) (W J : ℕ) :=
  capCost a b J + (2*k*(formSize a b:ℝ) + (2*(k:ℝ))^2) * (1/(W:ℝ))

theorem capBandCost_zero (a : Fin k → ℕ) (b : Fin k → ℤ) {W J : ℕ → ℕ}
    (hW : Tendsto W atTop atTop) (hJ : Tendsto J atTop atTop) :
    Tendsto (fun i => capBandCost a b (W i) (J i)) atTop (𝓝 0) := by
  have h := (capCost_zero a b).comp hJ
  have h' : Tendsto (fun i => 1/(W i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hW)
  simpa only [mul_zero, add_zero, capBandCost, Function.comp_def] using
    h.add (h'.const_mul (2*k*(formSize a b:ℝ) + (2*(k:ℝ))^2))

theorem band_sample (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hm : LowLevel M W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hN : formSize a b ≤ N)
    (hd : modulus (capPeriod M W.factorial J) (primeBand W z) ∣ N) :
    ‖dyadicAverage a b N w (fun j => (s j).finitePart (c j) z) -
      capMean a b M W J s c w * ∏ p ∈ primeBand W z, digitMean a b p (siteRatio s c)‖ ≤
        capCost a b J + 2*k*(formSize a b:ℝ) * (1/(W:ℝ)) := by
  let F := fun j => cappedSite (s j) (c j) W J
  let Z := siteRatio s c
  let S := primeBand W z
  let G := withDigits F Z S
  have hN' := (formSize_pos a b).trans_le hN
  have h0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hN'
  have hF (j) : Weight (capPeriod M W.factorial J) (F j) :=
    ((s j).factorial_stable (hq j)).weight W.factorial_pos J M
  have hZ (j) : MultiplicativeDisk (Z j) := (s j).mult.ratio (c j).phase
  have hZ' (p) (h : p ∈ S) (j) := (hZ j).2.1 p ((mem_primeBand hz).mp h).1.pos
  have he := digit_product_sample ha (capPeriod_pos hM W.factorial_pos J)
    (hw.enlarge (dvd_mul_right _ _)) hF hN (primeBand_good hz hm J) hZ' hd
  change ‖dyadicAverage _ _ _ _ _ - cycle _ (periodicProduct _ a b w F) * _‖ ≤ _
  rw [← he,dyadicAverage,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ h0]
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  rw [← Nat.cast_mul,Nat.floor_natCast] at h
  apply (joint_change ha hw h (G:=G)
    (fun j n hn => by
      rw [positivePart,ite_eq_right hn.ne']
      exact ((s j).finite_disk (c j) z).2.1 _ hn)
    (fun j n _ => (withDigits_weight hF hZ' j).2 n)).trans
  refine (sum_le_sum (fun j _ => (s j).band_total hm.1 hz (hq j) (formSize a b*N) J)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,capCost]
  ring

theorem band_sample_independent (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hm : LowLevel M W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (hN : formSize a b ≤ N)
    (hd : modulus (capPeriod M W.factorial J) (primeBand W z) ∣ N) :
    ‖dyadicAverage a b N w (fun j => (s j).finitePart (c j) z) -
      capMean a b M W J s c w * ∏ j, bandScalar W z (siteRatio s c j)‖ ≤
        capBandCost a b W J := by
  have hh : ‖capMean a b M W J s c w‖ ≤ 1 :=
    cycle_norm (capPeriod_pos hM W.factorial_pos J) (capRow_weight a b J hw hq).2
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  refine (add_le_add (d:=(2*(k:ℝ))^2*(1/(W:ℝ))) (band_sample (s:=s) ha hM hw hm hz hq hN hd) ?_).trans_eq ?_
  · rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans
      (band_independence hm.1 hz hr (fun j => (s j).mult.ratio (c j).phase))
  · unfold capBandCost
    ring

theorem arithmetic_band_low (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hm : LowLevel M W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (s : Fin k → GeneralSite) (J : ℕ) :
    ‖generalArithmetic a b M s c w z -
      capMean a b M W J s c w * ∏ j, bandScalar W z (siteRatio s c j)‖ ≤
        capBandCost a b W J := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨P,hP,h⟩ := general_arithmetic_residue ha hM hw s
    (c:=c) (z:=z) (fun j => (Nat.cast_le.mpr (hq j)).trans hz) ε he
  let Q := modulus (capPeriod M W.factorial J) (primeBand W z)
  let N := Q*P*formSize a b
  have hQ : 0 < Q := modulus_pos (capPeriod_pos hM W.factorial_pos J)
    (fun _ h => ((mem_primeBand hz).mp h).1)
  have hN : formSize a b ≤ N := Nat.le_mul_of_pos_left _ (Nat.mul_pos hQ hP)
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h N hN (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
      (band_sample_independent ha hM hw hm hz hq hr hN
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))

theorem arithmetic_band (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hm : M ≤ W) (hz : (W:ℝ) ≤ z) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (s : Fin k → GeneralSite) (J : ℕ) :
    ‖generalArithmetic a b M s c w z -
      capMean a b M W J s c w * ∏ j, bandScalar W z (siteRatio s c j)‖ ≤
        capBandCost a b W J :=
  arithmetic_band_low ha hM hw (LowLevel.of_le hM hm) hz hq hr s J

end
end AffineElliott
end
