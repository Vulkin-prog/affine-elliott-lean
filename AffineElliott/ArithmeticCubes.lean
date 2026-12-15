module

public import AffineElliott.SampleLimits
public import AffineElliott.CapProjection

/-! # Haar cubes as limits of complete residue averages and of dyadic samples -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {s : Fin k → GeneralSite} {c : Fin k → Candidate} {z : ℝ}

def arithmeticRow (a : Fin k → ℕ) (b : Fin k → ℤ) (z : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  siteRow a b (fun j => positivePart ((s j).finitePart (c j) z)) w

theorem arithmeticRow_bound (hw : Weight M w) (a : Fin k → ℕ) (b : Fin k → ℤ) (z : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (n : ℕ) :
    ‖arithmeticRow a b z s c w n‖ ≤ 1 :=
  siteRow_bound a b (fun j => positivePart_bound ((s j).finite_disk _ _).2.1) hw n

theorem GeneralSite.finite_floor (s : GeneralSite) (c : Candidate) (hz : 0 ≤ z) :
    s.finitePart c z = s.finitePart c ⌊z⌋₊ := by
  have he (n : ℕ) : smooth z n = smooth ⌊z⌋₊ n := by
    simp only [smooth,Nat.cast_le,Nat.le_floor_iff hz]
  funext n
  simp only [GeneralSite.finitePart,lowPart,he]

theorem arithmetic_floor (hz : 0 ≤ z) :
    arithmeticRow a b z s c w = arithmeticRow a b ⌊z⌋₊ s c w := by
  simp only [arithmeticRow,fun j => (s j).finite_floor (c j) hz]

theorem arithmetic_cap {W : ℕ} {Y : ℝ} {I : Finset ℕ}
    (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ j, (c j).q ≤ W) (hx : (formSize a b:ℝ) ≤ Y) (hi : InScale Y I)
    (s : Fin k → GeneralSite) (J : ℕ) :
    ∑ n ∈ I, ‖capRow a b M W J s c w n - arithmeticRow a b W s c w n‖ ≤
      capCost a b J * Y := by
  let F := fun j => cappedSite (s j) (c j) W J
  let G := fun j => positivePart ((s j).finitePart (c j) W)
  have hf (j) : Weight (capPeriod M W.factorial J) (F j) :=
    ((s j).factorial_stable (hq j)).weight W.factorial_pos J M
  have hp := lin_in_scale ha hx hi
  let N := ⌊(formSize a b:ℝ)*Y⌋₊
  calc
    _ ≤ ∑ n ∈ I, ∑ j, ‖F j (lin (a j) (b j) n) - G j (lin (a j) (b j) n)‖ := by
      refine sum_le_sum fun n hn => ?_
      have hh := fun j => (mem_Ioc.mp (hp n hn j)).1
      rw [arithmeticRow,siteRow,capRow_identity hM W J s c w hq hh,← mul_sub,norm_mul]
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

theorem sample_cap {N W J : ℕ → ℕ} {w : ℕ → ℕ → ℂ} {c : ℕ → Fin k → Candidate}
    (ha : Forms a b) (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hn : Tendsto N atTop atTop) (hj : Tendsto J atTop atTop)
    (hq : ∀ᶠ i in atTop, ∀ j, (c i j).q ≤ W i) (s : ℕ → Fin k → GeneralSite) (d : ℕ) :
    sampleSmall N d (fun i n => capRow a b M (W i) (J i) (s i) (c i) (w i) n -
      arithmeticRow a b (W i) (s i) (c i) (w i) n) := by
  apply sample_of_mass hn
  · filter_upwards [hq] with i hi n
    exact (norm_sub_le _ _).trans ((add_le_add ((capRow_weight a b (J i) (s:=s i)
      (hw i) hi).2 n) (arithmeticRow_bound (hw i) a b _ _ _ n)).trans_eq (by norm_num))
  intro ε hε
  filter_upwards [hq,hn.eventually_ge_atTop (formSize a b),hj.eventually (capCost_small a b hε)]
    with i hi hx hc
  rw [Real.norm_of_nonneg (sum_nonneg fun n _ => norm_nonneg _)]
  exact (arithmetic_cap ha hM (hw i) hi (Nat.cast_le.mpr hx) (closedDyad_inScale
    (Nat.cast_nonneg _)) (s i) (J i)).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))

/-- Integrate independent Haar base and step variables by the finite
quotient definition. The caps retain successively more valuation digits. -/
def haarMoment (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (z : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  limUnder atTop fun J => residueMoment (d+1) (capModulus M ⌊z⌋₊ J)
    (capRow a b M ⌊z⌋₊ J s c w)

theorem haar_limits (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ j, ((c j).q:ℝ) ≤ z) (s : Fin k → GeneralSite) (d : ℕ) :
    Tendsto (fun J => residueMoment (d+1) (capModulus M ⌊z⌋₊ J) (capRow a b M ⌊z⌋₊ J s c w))
        atTop (𝓝 (haarMoment d a b M z s c w)) ∧
    Tendsto (sampleMoment (d+1) (arithmeticRow a b z s c w))
        atTop (𝓝 (haarMoment d a b M z s c w)) := by
  have hz := (Nat.cast_nonneg _).trans (hq ⟨0,ha.1⟩)
  have hq' (j) := Nat.le_floor (hq j)
  rw [arithmetic_floor hz]
  apply sample_limits (p:=fun J => sampleMoment (d+1) (capRow a b M ⌊z⌋₊ J s c w))
  · exact fun J => sample_periodic (capModulus_pos hM _ J) (capRow_weight a b J hw hq') d
  intro J N hJ hN
  simp only [dist_eq_norm]
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  exact sample_stable (u:=fun i => capRow a b M ⌊z⌋₊ (J i) s c w)
    (v:=fun _ => arithmeticRow a b ⌊z⌋₊ s c w)
    (Eventually.of_forall fun i => (capRow_weight a b (J i) hw hq').2)
    (Eventually.of_forall fun _ => arithmeticRow_bound hw _ _ _ _ _)
    (sample_cap ha hM (fun _ => hw) hN hJ (Eventually.of_forall fun _ => hq') (fun _ => s) d)

theorem haar_bounds (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ j, ((c j).q:ℝ) ≤ z) (s : Fin k → GeneralSite) (d : ℕ) :
    0 ≤ haarMoment d a b M z s c w ∧ haarMoment d a b M z s c w ≤ 1 := by
  have ht := (haar_limits ha hM hw hq s d).1
  exact ⟨ge_of_tendsto ht (Eventually.of_forall fun _ => residueMoment_nonneg _ _ _),
    le_of_tendsto ht (Eventually.of_forall fun J =>
      residueMoment_le _ (capRow_weight a b J hw fun j => Nat.le_floor (hq j)))⟩

end
end AffineElliott
end
