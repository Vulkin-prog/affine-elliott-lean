module

public import AffineElliott.CenteredRows
public import AffineElliott.LargeModel
public import AffineElliott.Separate
public import AffineElliott.LocalTests

/-! # Maximal local cancellation for centered rough and Liouville observations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M D : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {X : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {α : ℝ} {y : ℕ → Fin k → ℝ}

theorem Observation.disk (A : Observation) (y : ℝ) (n : ℕ) : ‖A.value y n‖ ≤ 1 :=
  positivePart_bound (fun _ hn => A.bound _ (parts_pos y hn).2 _) n

def Observation.switch (A : Observation) (e r : Bool) : Observation where
  test n u := if r then conjChoice e (A.test n u) else 1
  bound n hn u := by
    split
    · rw [conjChoice_norm]; exact A.bound _ hn _
    · exact norm_one.le

def Observation.scale (A : Observation) (Y y : ℝ) (e r : Bool) :=
  if r then (1:ℂ) else conjChoice e (A.mean Y y)

theorem Observation.switch_scale (A : Observation) (Y y : ℝ) (e r : Bool)
    {n : ℕ} (hn : 0 < n) :
    ‖A.scale Y y e r‖ ≤ 1 ∧
    conjChoice e (if r then A.value y n else A.mean Y y) =
      A.scale Y y e r * (A.switch e r).value y n ∧
    A.scale Y y e r * (A.switch e r).mean Y y =
      (if r then 1 else floorRatio Y) * conjChoice e (A.mean Y y) := by
  have hfix (x : ℝ) : conjChoice e (x:ℂ) = x := by cases e <;> simp
  cases r with
  | true =>
    simp [scale, switch, value, positivePart, hn.ne', mean, map_div₀, hfix, map_ofNat]
  | false =>
    have hmean : (A.switch e false).mean Y y = floorRatio Y := by
      simp [mean, switch, floorRatio]
      ring
    rw [hmean]
    simp [scale, switch, value, positivePart, hn.ne', mul_comm, A.mean_bound]

theorem observation_joint (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hy : ∀ᶠ i in atTop, ∀ j, exp ((log (X i))^α) ≤ y i j ∧ y i j ≤ X i)
    (A : ℕ → Fin k → Observation) :
    negligible X (fun i =>
      joint a b (fun j => (A i j).value (y i j)) (w i) (closedDyad (X i)) -
      joint a b (fun j _ => (A i j).mean (X i) (y i j)) (w i) (closedDyad (X i))) := by
  intro δ hδ
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (observation_uniform hGRH ha hM hα hu hδ)
  let j : Fin k := ⟨0,ha.1⟩
  have hcut := tendsto_exp_atTop.comp ((log_power_grows hα).comp hX)
  filter_upwards [hy,hX.eventually_ge_atTop Y,hX.eventually_ge_atTop 0,
    hcut.eventually_ge_atTop Y] with i hi hx hx' hc
  have he := hY Y le_rfl j (X i) hx (y i) (le_trans hc (hi j).1)
    (fun l _ => (hi l).1) (fun l => (hi l).2) (A i) (w i) (hw i)
    _ (closedDyad_inScale hx')
  simpa only [joint, sum_mul] using he

theorem observation_switch_rule (hGRH : DirichletLNonvanishingRightOfHalf)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    (hy : ∀ᶠ i in atTop, ∀ j, exp ((log (X i))^α) ≤ y i j ∧ y i j ≤ X i)
    (A : ℕ → Fin k → Observation) :
    SwitchRule X M (fun i j => (A i j).value (y i j))
      (fun i j _ => (A i j).mean (X i) (y i j)) := by
  intro t a b ha j e r z hz
  let U := fun i l => (A i (j l)).switch (e l) (r l)
  let c := fun i l => (A i (j l)).scale (X i) (y i (j l)) (e l) (r l)
  have hh := observation_joint hGRH ha hM hα hu hX hz (y:=fun i l => y i (j l))
    (hy.mono fun i hi l => hi (j l)) U
  apply joint_scaled_switch ha hX hz (c:=c) (r:=r) hh
  refine Eventually.of_forall fun i l => ?_
  have hm {n : ℕ} (hn : 0 < n) := (A i (j l)).switch_scale (X i) (y i (j l)) (e l) (r l) hn
  refine ⟨(hm (n:=1) one_pos).1, fun n hn => ?_⟩
  refine ⟨?_,?_,(hm hn).2.2⟩
  · simp only [switched, ite_apply]
    exact (hm hn).2.1
  · rw [chosen, conjChoice_norm]
    exact Observation.mean_bound _ _ _

def observationError (a : Fin k → ℕ) (b : Fin k → ℤ) (Y : ℝ)
    (A : Fin k → Observation) (y : Fin k → ℝ) (w : ℕ → ℂ) (n : ℕ) :=
  w n * ((∏ j, (A j).value (y j) (lin (a j) (b j) n)) -
    ∏ j, (A j).mean Y (y j))

theorem observations_separated (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hy : ∀ᶠ i in atTop, ∀ j, exp ((log (X i))^α) ≤ y i j ∧ y i j ≤ X i)
    (A : ℕ → Fin k → Observation) (hgap : FormGap a b D) :
    SeparatedMoments D X (fun i => observationError a b (X i) (A i) (y i) (w i)) := by
  have h := (observation_switch_rule hGRH hM hα hu hX hy A).separated ha hgap hX hw
  have he : (fun i => observationError a b (X i) (A i) (y i) (w i)) =
      (fun i => rowDifference a b (fun j => (A i j).value (y i j))
        (fun j _ => (A i j).mean (X i) (y i j)) (w i)) := by
    funext i n
    simp only [observationError, rowDifference, siteRow, mul_sub]
  rwa [he]

/-- Theorem 6.2, third array. All sites obey the standard cutoff range. -/
theorem local_observations (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hy : ∀ᶠ i in atTop, ∀ j, exp ((log (X i))^α) ≤ y i j ∧ y i j ≤ X i)
    (A : ℕ → Fin k → Observation) {H : ℕ → ℕ} (hH : Tendsto H atTop atTop)
    (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C
       (localTest W (d+1) (observationError a b (X i) (A i) (y i) (w i))) / X i)
      atTop (𝓝 0) := by
  apply local_of_separated hX hH C W d (Nat.succ_pos _)
    _ (observations_separated hGRH ha hM hα hu hX hw hy A (formGap_spec a b))
  refine Eventually.of_forall fun i x => ?_
  rw [observationError,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ((hw i).2 _)).trans
  exact (norm_sub_le _ _).trans ((add_le_add
    (prod_unit_bound fun j _ => Observation.disk _ _ _)
    (prod_unit_bound fun j _ => Observation.mean_bound _ _ _)).trans_eq (by norm_num))

end
end AffineElliott
end
