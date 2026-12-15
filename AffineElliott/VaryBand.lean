module

public import AffineElliott.BandSwitch
public import AffineElliott.FreeMultiplier

/-! # The band estimate with separate splitting points for arbitrary sites -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M W : ℕ} {z x : ℝ}

theorem freeze_ratio (s : GeneralSite) (c : Candidate) (z : ℝ) {n : ℕ} (hn : 0 < n) :
    ratio (s.freeze z c).f c.H n = lowPart z (ratio s.f c.H) n := by
  change c.H n * lowPart z (ratio s.f c.H) n * conj (c.H n) = _
  rw [mul_right_comm,c.phase.cancel hn,one_mul]

theorem freeze_kernel (s : GeneralSite) (c : Candidate) (z x : ℝ) :
    siteKernel (s.freeze z c) c x = siteKernel s c (min z x) := by
  funext n
  by_cases he : n = 0
  · simp [siteKernel,positivePart,he]
  have hn := Nat.pos_of_ne_zero he
  rw [siteKernel,siteKernel,positivePart,positivePart,ite_eq_right he,ite_eq_right he,
    GeneralSite.model,lowPart,freeze_ratio s c _ (parts_pos x hn).1,GeneralSite.model,
    lowPart,lowPart,smooth_smooth _ _ hn]

theorem freeze_scalar (s : GeneralSite) (c : Candidate) (hw : (W:ℝ) ≤ z) (hz : z ≤ x) :
    siteScalar (s.freeze z c) c W x = siteScalar s c W z := by
  have hs : primeBand W z ⊆ primeBand W x := by
    intro p hp
    obtain ⟨h,h',h''⟩ := (mem_primeBand hw).mp hp
    exact (mem_primeBand (hw.trans hz)).mpr ⟨h,h',h''.trans hz⟩
  unfold siteScalar bandScalar
  rw [← prod_subset hs (f:=fun p => expectedDigit p (ratio (s.freeze z c).f c.H p))]
  · refine prod_congr rfl fun p hp => ?_
    obtain ⟨h,_,h'⟩ := (mem_primeBand hw).mp hp
    rw [freeze_ratio s c _ h.pos,lowPart,smooth_prime _ h,ite_eq_left h']
  intro p hp he
  obtain ⟨h,h',_⟩ := (mem_primeBand (hw.trans hz)).mp hp
  have hu : ¬(p:ℝ) ≤ z := fun hv => he ((mem_primeBand hw).mpr ⟨h,h',hv⟩)
  rw [freeze_ratio s c _ h.pos,lowPart,smooth_prime _ h,ite_eq_right hu,(s.mult.ratio c.phase).1]
  simp [expectedDigit]

theorem freeze_reduced (s : GeneralSite) (c : Candidate) (hw : (W:ℝ) ≤ z) (hz : z ≤ x) :
    reducedKernel (s.freeze z c) c W x = reducedKernel s c W z := by
  funext n
  rw [reducedKernel,reducedKernel,freeze_scalar s c hw hz,freeze_kernel,min_eq_right hw]

theorem SwitchRule.congr {X : ℕ → ℝ} {F G U V : ℕ → Fin k → ℕ → ℂ}
    (h : SwitchRule X M F G) (he : ∀ᶠ i in atTop, F i = U i ∧ G i = V i) :
    SwitchRule X M U V := by
  intro t a b ha j e r w hw
  apply (h t a b ha j e r w hw).congr
  filter_upwards [he] with i hi
  rw [hi.1,hi.2]

theorem variable_switch {X : ℕ → ℝ} {W : ℕ → ℕ} {A : ℝ} {c : ℕ → Fin k → Candidate}
    {z : ℕ → Fin k → ℝ} (hM : 0 < M) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) 1 ∧
      ∀ j, (c i j).q ≤ W i ∧ (W i:ℝ) ≤ z i j ∧ z i j ≤ splitScale (X i) 1)
    (s : ℕ → Fin k → GeneralSite) :
    SwitchRule X M (fun i j => siteKernel (s i j) (c i j) (z i j))
      (fun i j => reducedKernel (s i j) (c i j) (W i) (z i j)) := by
  apply (model_switch_rule hM le_rfl hA hX hW hc (hz.mono fun _ hi =>
    ⟨hi.1,fun j => (hi.2 j).1⟩) (fun i j => (s i j).freeze (z i j) (c i j))).congr
  filter_upwards [hz] with i hi
  constructor
  · funext j
    rw [freeze_kernel,min_eq_left (hi.2 j).2.2]
  exact funext fun j => freeze_reduced _ _ (hi.2 j).2.1 (hi.2 j).2.2

end
end AffineElliott
end
