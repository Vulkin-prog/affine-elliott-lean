module

public import AffineElliott.PhaseWindow
public import AffineElliott.GlobalGowers

/-! # Recovering the mass of a capped model by a fixed periodic test -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M W J : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {Y α : ℝ}
    {s : Fin k → GeneralSite} {c : Fin k → Candidate} {w : ℕ → ℂ}

def capModulus (M W J : ℕ) := capPeriod M W.factorial J

def testRow (a : Fin k → ℕ) (b : Fin k → ℤ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (n : ℕ) :=
  w n * conj (capRow a b M W J s c w n)

def testFactor (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  generalFactor a b (capModulus M W J) Y α s c (testRow a b M W J s c w)

theorem capModulus_pos (hm : 0 < M) (W J : ℕ) : 0 < capModulus M W J :=
  capPeriod_pos hm W.factorial_pos J

theorem testRow_weight (a : Fin k → ℕ) (b : Fin k → ℤ) (J : ℕ)
    (hw : Weight M w) (hq : ∀ j, (c j).q ≤ W) (s : Fin k → GeneralSite) :
    Weight (capModulus M W J) (testRow a b M W J s c w) :=
  (hw.enlarge (dvd_mul_right _ _)).mul (capRow_weight a b J (s:=s) hw hq).conjugate

theorem capRow_identity {Q : ℕ} (hQ : 0 < Q) (W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ)
    (hq : ∀ j, (c j).q ≤ W) {n : ℕ} (hn : ∀ j, 0 < lin (a j) (b j) n) :
    capRow a b Q W J s c w n = w n * ∏ j, cappedSite (s j) (c j) W J (lin (a j) (b j) n) :=
  periodicProduct_eq (capModulus_pos hQ W J)
    (fun j => (((s j).factorial_stable (hq j)).weight W.factorial_pos J Q).1) _ hn

theorem cap_test_identity (hM : 0 < M) (J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ)
    (hq : ∀ j, (c j).q ≤ W) {n : ℕ} (hn : ∀ j, 0 < lin (a j) (b j) n) :
    capRow a b (capModulus M W J) W J s c (testRow a b M W J s c w) n =
      ((‖capRow a b M W J s c w n‖^2 : ℝ):ℂ) := by
  rw [capRow_identity (capModulus_pos hM W J) _ _ _ _ _ hq hn,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, testRow, mul_right_comm,
    ← capRow_identity hM W J s c w hq hn]

theorem cap_test_bound (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hu : ‖ampProduct Y α s c‖ ≤ 1)
    (hm : M ≤ W) (hz : (W:ℝ) ≤ splitScale Y α) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (J : ℕ) :
    ‖capAmplitude Y α W s c * capMean a b (capModulus M W J) W J s c
      (testRow a b M W J s c w)‖ ≤ ‖testFactor a b Y α M W J s c w‖ + capBandCost a b W J := by
  have h := arithmetic_band_low ha (capModulus_pos hM W J) (testRow_weight a b J hw hq s)
    ((LowLevel.of_le hM hm).cap J) hz hq hr s J
  apply sub_le_iff_le_add'.mp
  refine (norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev, testFactor, generalFactor, capAmplitude, mul_assoc, mul_comm (∏ j, siteScalar _ _ _ _),
    ampProduct, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans h

theorem cap_profile_mass (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hx : (formSize a b:ℝ) ≤ Y) (hu : ‖ampProduct Y α s c‖ ≤ 1)
    (hm : M ≤ W) (hz : (W:ℝ) ≤ splitScale Y α) (hq : ∀ j, (c j).q ≤ W)
    (hr : ∀ p : ℕ, W < p → p.Prime → SimpleRoots a b p) (J d : ℕ) :
    ∑ n ∈ closedDyad Y, ‖capProfile a b Y α M W J s c w n‖^(2^(d+1)) ≤
      4*(capModulus (capModulus M W J) W J : ℝ) +
      2*Y*(‖testFactor a b Y α M W J s c w‖ + capBandCost a b W J) := by
  let P := capModulus M W J
  let R := capModulus P W J
  let A := capAmplitude Y α W s c
  let F := capRow a b M W J s c w
  let G := capRow a b P W J s c (testRow a b M W J s c w)
  let I := closedDyad Y
  have hY := (show (1:ℝ) ≤ formSize a b by exact_mod_cast formSize_pos a b).trans hx
  have hi := closedDyad_inScale (zero_le_one.trans hY)
  have hP := capModulus_pos hM W J
  have hR := capModulus_pos hP W J
  have hG : Weight R G := capRow_weight a b J (testRow_weight a b J hw hq s) hq
  have hA : ‖A‖ ≤ 1 := capAmplitude_bound hu W
  have ht : ‖A * cycle R G‖ ≤ ‖testFactor a b Y α M W J s c w‖ + capBandCost a b W J :=
    cap_test_bound ha hM hw hu hm hz hq hr J
  have hG' : (∑ n ∈ I, G n) = ↑(∑ n ∈ I, ‖F n‖^2) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun n hn => cap_test_identity hM J s c w hq
      (fun j => (mem_Ioc.mp (lin_in_scale ha hx hi n hn j)).1)
  calc
    _ ≤ ‖A * ∑ n ∈ I, G n‖ := by
      rw [hG',norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_sum]
      apply sum_le_sum
      intro n _
      have hh : ‖capProfile a b Y α M W J s c w n‖ ≤ 1 := capProfile_bound hu hw hq a b J n
      apply (pow_le_pow_of_le_one (norm_nonneg _) hh (show 2 ≤ 2^(d+1) from
        le_self_pow₀ (by decide) (by omega))).trans
      rw [capProfile,norm_mul,wave_norm,mul_one,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (norm_nonneg _) hA (by decide)) (by positivity)
    _ ≤ ‖A * ((∑ n ∈ I, G n) - I.card * cycle R G)‖ + ‖(I.card:ℂ) * (A * cycle R G)‖ := by
      rw [mul_sub,mul_left_comm A (I.card:ℂ)]
      exact norm_le_norm_sub_add _ _
    _ ≤ _ := by
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hA).trans (periodic_count hR hG hi))
        (mul_le_mul (closedDyad_card hY) ht (norm_nonneg _) (by linarith))

end
end AffineElliott
end
