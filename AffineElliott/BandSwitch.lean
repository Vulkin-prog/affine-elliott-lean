module

public import AffineElliott.ModelBand

/-! # Uniform comparison between the model at the split and the model at an earlier cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {W : ℕ → ℕ} {w : ℕ → ℕ → ℂ} {α A : ℝ}
    {c : ℕ → Fin k → Candidate}

theorem kernel_freeze (s : GeneralSite) (c : Candidate) {z u : ℝ} (hu : u ≤ z)
    {n : ℕ} (hn : 0 < n) :
    siteKernel (s.freeze u c) c z n = siteKernel s c u n := by
  have h1 : smooth u (rough z n) = 1 := by
    rw [← min_eq_left hu, ← smooth_smooth u z (parts_pos z hn).2,
      smooth_rough _ hn, smooth_one]
  rw [siteKernel,siteKernel,positivePart,positivePart,ite_eq_right hn.ne',ite_eq_right hn.ne',
    (s.freeze u c).model_exact _ c.phase hn]
  change s.model u c.H (smooth z n) * c.H (rough z n) = _
  rw [← s.model_high c (parts_pos _ hn).2 h1,split_input (s.model_disk u c) _ hn]

theorem scalar_freeze (s : GeneralSite) (c : Candidate) {W : ℕ} {z : ℝ} (h : (W:ℝ) ≤ z) :
    siteScalar (s.freeze W c) c W z = 1 := by
  unfold siteScalar bandScalar
  apply prod_eq_one
  intro p hp
  obtain ⟨hp,hw,_⟩ := (mem_primeBand h).mp hp
  have hh : smooth W p = 1 := by
    rw [smooth_prime _ hp,ite_eq_right (by exact_mod_cast not_le.mpr hw)]
  change expectedDigit p (s.model W c.H p * conj (c.H p)) = 1
  rw [s.model_high c hp.pos hh,c.phase.cancel hp.pos]
  simp [expectedDigit]

theorem kernel_choose (s : GeneralSite) (c : Candidate) (e : Bool) (z : ℝ)
    {n : ℕ} (hn : 0 < n) :
    siteKernel (s.choose e) (c.choose e) z n = conjChoice e (siteKernel s c z n) := by
  rw [siteKernel,siteKernel,positivePart,positivePart,ite_eq_right hn.ne',ite_eq_right hn.ne',
    (s.choose e).model_exact _ (c.choose e).phase hn, s.model_exact _ c.phase hn,
    Candidate.choose_H, map_mul]
  rfl

theorem scalar_choose (s : GeneralSite) (c : Candidate) (e : Bool) (W : ℕ) (z : ℝ) :
    siteScalar (s.choose e) (c.choose e) W z = conjChoice e (siteScalar s c W z) := by
  unfold siteScalar bandScalar
  rw [map_prod]
  refine prod_congr rfl fun p _ => ?_
  rw [expectedDigit,expectedDigit,ratio,ratio,Candidate.choose_H,map_add,map_div₀,map_sub,
    map_one,map_mul,map_natCast,conjChoice_conj]
  rfl

theorem Candidate.choose_box {c : Candidate} {Y : ℝ} (h : c.inBox Y A) (e : Bool) :
    (c.choose e).inBox Y A := by
  cases e
  · exact h
  · exact ⟨h.1,(abs_neg c.t).trans_le h.2⟩

theorem Candidate.choose_q (c : Candidate) (e : Bool) : (c.choose e).q = c.q := by
  cases e <;> rfl

def reducedKernel (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) (n : ℕ) :=
  siteScalar s c W z * siteKernel s c W n

theorem reducedKernel_bound (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) (n : ℕ) :
    ‖reducedKernel s c W z n‖ ≤ 1 := by
  rw [reducedKernel,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (siteScalar_bound _ _ _ _)).trans
    (siteKernel_bound _ _ _ _)

def bandPrefactor (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) (e r : Bool) :=
  if r then (1:ℂ) else conjChoice e (siteScalar s c W z)

theorem bandPrefactor_bound (s : GeneralSite) (c : Candidate) (W : ℕ) (z : ℝ) (e r : Bool) :
    ‖bandPrefactor s c W z e r‖ ≤ 1 := by
  unfold bandPrefactor
  split
  · exact norm_one.le
  rw [conjChoice_norm]
  exact siteScalar_bound _ _ _ _

theorem bandPrefactor_switch (s : GeneralSite) (c : Candidate) {W : ℕ} {z : ℝ}
    (hz : (W:ℝ) ≤ z) (e r : Bool) {n : ℕ} (hn : 0 < n) :
    conjChoice e (if r then siteKernel s c z n else reducedKernel s c W z n) =
      bandPrefactor s c W z e r * siteKernel (s.variant W c e r) (c.choose e) z n ∧
    bandPrefactor s c W z e r * reducedKernel (s.variant W c e r) (c.choose e) W z n =
      conjChoice e (reducedKernel s c W z n) := by
  cases r with
  | true =>
    simp only [bandPrefactor, GeneralSite.variant, reducedKernel, ↓reduceIte, one_mul,
      kernel_choose _ _ _ _ hn, scalar_choose,map_mul,and_self]
  | false =>
    simp only [bandPrefactor, GeneralSite.variant, reducedKernel, Bool.false_eq_true,
      ↓reduceIte, kernel_choose _ _ _ _ hn, scalar_choose, kernel_freeze _ _ hz hn,
      kernel_freeze _ _ le_rfl hn, scalar_freeze _ _ hz,map_one,one_mul,map_mul,and_self]

/-- The shared cancellation also holds for arbitrary assignments of the
sites to either side of the band. -/
theorem model_switch_rule (hM : 0 < M) (hu : α ≤ 1) (hA : 1 ≤ A)
    (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    (s : ℕ → Fin k → GeneralSite) :
    SwitchRule X M (fun i j => siteKernel (s i j) (c i j) (splitScale (X i) α))
      (fun i j => reducedKernel (s i j) (c i j) (W i) (splitScale (X i) α)) := by
  intro t a b ha j e r w hw
  let z := fun i => splitScale (X i) α
  let U := fun i l => (s i (j l)).variant (W i) (c i (j l)) (e l) (r l)
  let T := fun i l => (c i (j l)).choose (e l)
  let P := fun i l => bandPrefactor (s i (j l)) (c i (j l)) (W i) (z i) (e l) (r l)
  have hb : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ l, (T i l).q ≤ W i := by
    filter_upwards [hz] with i hi
    exact ⟨hi.1, fun l => ((c i (j l)).choose_q _).trans_le (hi.2 (j l))⟩
  have hh := joint_model_band ha hM hu hA hX hW hw
    (c:=T) (hc.mono fun _ hi l => Candidate.choose_box (hi (j l)) (e l)) hb U
  apply joint_scaled_switch ha hX hw (c:=P) (r:=fun _ => true) hh
  filter_upwards [hz] with i hi l
  refine ⟨bandPrefactor_bound _ _ _ _ _ _, fun n hn => ?_⟩
  have he := bandPrefactor_switch (s i (j l)) (c i (j l)) hi.1 (e l) (r l) hn
  refine ⟨?_,?_,?_⟩
  · simp only [switched,ite_apply]
    exact he.1
  · rw [chosen,conjChoice_norm]
    exact reducedKernel_bound _ _ _ _ _
  · rw [ite_eq_left rfl,one_mul]
    exact he.2

theorem SeparatedMoments.scale {V : ℕ → ℕ → ℂ} {D : ℕ} (h : SeparatedMoments D X V)
    {u : ℕ → ℂ} (hu : ∀ᶠ i in atTop, ‖u i‖ ≤ 1) :
    SeparatedMoments D X (fun i n => u i * V i n) := by
  intro ι _ _ v hv e
  have h' : ∀ᶠ i in atTop, ‖∏ l, conjChoice (e l) (u i)‖ ≤ 1 := by
    filter_upwards [hu] with i hi
    exact prod_unit_bound fun l _ => (conjChoice_norm _ _).trans_le hi
  apply ((h ι v hv e).mul_bound (G:=fun i => ∏ l, conjChoice (e l) (u i)) h').congr
  exact Eventually.of_forall fun i => by simp only [shiftWord, map_mul, prod_mul_distrib, mul_sum]

def ampProduct (Y α : ℝ) (s : Fin k → GeneralSite) (c : Fin k → Candidate) :=
  ∏ j, (s j).amplitude Y (splitScale Y α) (c j).H

def reducedRow (a : Fin k → ℕ) (b : Fin k → ℤ) (Y α : ℝ) (W : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (n : ℕ) :=
  ampProduct Y α s c * siteRow a b (fun j => reducedKernel (s j) (c j) W (splitScale Y α)) w n

theorem ampProduct_bound {Y : ℝ} {s : Fin k → GeneralSite} (hY : 0 < Y) (hα : 0 < α)
    (hl : 1 ≤ log Y) (hs : ∀ j, (s j).admissible Y α) (c : Fin k → Candidate) :
    ‖ampProduct Y α s c‖ ≤ 1 :=
  prod_unit_bound fun j _ => (s j).amplitude_bound hY
    (GeneralSite.split_le (hs j) hα hl) (c j).phase

theorem reducedRow_bound {Y : ℝ} {s : Fin k → GeneralSite} {w : ℕ → ℂ}
    (hw : Weight M w) (hY : 0 < Y) (hα : 0 < α) (hl : 1 ≤ log Y)
    (hs : ∀ j, (s j).admissible Y α) (c : Fin k → Candidate)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (W n : ℕ) :
    ‖reducedRow a b Y α W s c w n‖ ≤ 1 := by
  rw [reducedRow,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ampProduct_bound hY hα hl hs c)).trans
    (siteRow_bound a b (fun _ => reducedKernel_bound _ _ _ _) hw n)

variable {s : ℕ → Fin k → GeneralSite}

theorem reduced_separated (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i) :
    SeparatedMoments (formGap a b) X (fun i n => modelRow a b (X i) α (s i) (c i) (w i) n -
      reducedRow a b (X i) α (W i) (s i) (c i) (w i) n) := by
  have hu' : ∀ᶠ i in atTop, ‖ampProduct (X i) α (s i) (c i)‖ ≤ 1 := by
    filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hi hx hl
    exact ampProduct_bound hx hα hl hi _
  have hh := ((model_switch_rule hM hu hA hX hW hc hz s).separated ha (formGap_spec a b) hX hw).scale
    (u:=fun i => ampProduct (X i) α (s i) (c i)) hu'
  simp only [rowDifference, mul_sub] at hh
  have he : ∀ i n, modelRow a b (X i) α (s i) (c i) (w i) n =
      ampProduct (X i) α (s i) (c i) *
        siteRow a b (fun j => siteKernel (s i j) (c i j) (splitScale (X i) α)) (w i) n := by
    intro i n
    simp only [modelRow, modelSite, GeneralSite.approx, siteKernel, siteRow, prod_mul_distrib,
      ampProduct]
    ring
  simp only [he,reducedRow]
  exact hh

theorem local_reduced (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (hX : Tendsto X atTop atTop) (hW : Tendsto W atTop atTop)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).inBox (X i) A)
    (hz : ∀ᶠ i in atTop, W i ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ W i)
    {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) (C : ℝ) (d : ℕ) :
    LocalSmall X H C (fun i => blockGowers (d+1) (fun n =>
      modelRow a b (X i) α (s i) (c i) (w i) n -
      reducedRow a b (X i) α (W i) (s i) (c i) (w i) n)) := by
  apply separated_local_gowers hX hH C d _
    (reduced_separated ha hM hα hu hA hX hW hw hs hc hz)
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl n
  exact (norm_sub_le _ _).trans ((add_le_add (modelRow_bound (hw i) hx hα hl hi _ a b n)
    (reducedRow_bound (hw i) hx hα hl hi _ a b _ n)).trans_eq (by norm_num))

end
end AffineElliott
end
