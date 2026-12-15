module

public import AffineElliott.LocalOscillation
public import AffineElliott.LocalProfile

/-! # Selecting arbitrarily slowly growing periods in maximal approximation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Select a diverging cutoff by satisfying the fixed-cutoff
conditions for as many indices as the current sample permits. -/
theorem slow_selection {P : ℕ → ℕ → Prop}
    (hp : ∀ᶠ m in atTop, ∀ᶠ i in atTop, P m i) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧ ∀ᶠ i in atTop, P (W i) i := by
  refine ⟨fun i => Nat.findGreatest (fun m => P m i) i,?_,?_⟩
  · apply tendsto_atTop.2
    intro n
    obtain ⟨m,hm,hm'⟩ := (hp.and (eventually_ge_atTop n)).exists
    filter_upwards [hm,eventually_ge_atTop m] with i hi hmi
    exact hm'.trans (Nat.le_findGreatest (P:=fun m => P m i) hmi hi)
  obtain ⟨m,hm⟩ := hp.exists
  filter_upwards [hm,eventually_ge_atTop m] with i hi hmi
  exact Nat.findGreatest_spec (P:=fun m => P m i) hmi hi

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {C : ℝ} {d : ℕ}

theorem negligible_choice {E : Type*} [NormedAddCommGroup E] {F : ℕ → ℕ → E}
    {P : ℕ → ℕ → Prop} (hX : Tendsto X atTop atTop)
    (h : ∀ᶠ m in atTop, negligible X (F m) ∧ ∀ᶠ i in atTop, P m i) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧ (∀ᶠ i in atTop, P (W i) i) ∧
      negligible X (fun i => F (W i) i) := by
  have hp : ∀ᶠ m in atTop, ∀ᶠ i in atTop, P m i ∧ ‖F m i‖ ≤ 1/((m:ℝ)+1)*X i :=
    h.mono fun m hm => hm.2.and (hm.1 _ (by positivity))
  obtain ⟨W,hw,hh⟩ := slow_selection hp
  refine ⟨W,hw,hh.mono fun _ hi => hi.1,?_⟩
  intro ε hε
  have ht : Tendsto (fun i => 1/((W i:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hw
  filter_upwards [ht.eventually_le_const hε, hh,hX.eventually_ge_atTop 0] with i hi hi' hx
  exact hi'.2.trans (mul_le_mul_of_nonneg_right hi hx)

theorem UniformSmall.of_fixed_cuts {V : ℕ → ℕ → ℂ} {F : ℕ → ℕ → ℕ → ℂ} {P : ℕ → ℕ → Prop}
    (hX : Tendsto X atTop atTop) (hv : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 1)
    (h : ∀ᶠ m in atTop, UniformSmall X H C d (F m) ∧
      ∀ᶠ i in atTop, P m i ∧ ∀ n, ‖F m i n‖ ≤ 1)
    (ha : ∀ W : ℕ → ℕ, Tendsto W atTop atTop → (∀ᶠ i in atTop, P (W i) i) →
      UniformSmall X H C d (fun i n => V i n - F (W i) i n)) :
    UniformSmall X H C d V := by
  obtain ⟨W,hW,hp,hf⟩ := negligible_choice
    (F:=fun m i => maxTotal (X i) (H i) C (blockGowers (d+1) (F m i))) hX h
  have hh : UniformSmall X H C d (fun i => F (W i) i) := hf
  have hh' := ha W hW (hp.mono fun _ hi => hi.1)
  have hb : ∀ᶠ i in atTop, ∀ n, ‖V i n - F (W i) i n‖ ≤ 2 ∧ ‖F (W i) i n‖ ≤ 2 := by
    filter_upwards [hp,hv] with i hi hi' n
    exact ⟨(norm_sub_le _ _).trans ((add_le_add (hi' n) (hi.2 n)).trans_eq (by norm_num)),
      (hi.2 n).trans (by norm_num)⟩
  simpa only [sub_add_cancel] using hh'.add hh hb

theorem Weight.scale {P : ℕ} {w : ℕ → ℂ} (hw : Weight P w) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Weight P (fun n => z * w n) := by
  refine ⟨fun n => congrArg (z * ·) (hw.1 n), ?_⟩
  intro n
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hw.2 n)

open ErdosGRH
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {α A B ε : ℝ}

theorem local_high (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (hA : 1 ≤ A) (he : 2*ε < fitCost α)
    (hX : Tendsto X atTop atTop) (hH : Tendsto H atTop atTop)
    (hh : ∀ᶠ i in atTop, (H i:ℝ) ≤ 2*X i)
    (hw : ∀ i, Weight M (w i)) (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, (c i j).matchesSite (s i j) (X i) A ε)
    (hq : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ B)
    (hb : Tendsto (fun i => localFrequency (beta a b) (fun j => (c i j).t)
      (X i) (H i) (d+1)) atTop atTop) (C : ℝ) :
    UniformSmall X H C d (fun i => markedRow a b (s i) (w i)) := by
  let F := fun m i => capProfile a b (X i) α M m m (s i) (c i) (w i)
  let P := fun (m : ℕ) i => (m:ℝ) ≤ splitScale (X i) α ∧ ∀ j, (c i j).q ≤ m
  refine UniformSmall.of_fixed_cuts (F:=F) (P:=P) hX
    (Eventually.of_forall fun i n => markedRow_bound (hw i) _ _ n) ?_
    (fun W hW hz => local_periodic_reduction hGRH ha hM hα hu hA he hX hW hW hw hs hc hz hH C d)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with m hm
  let V := fun i n => capAmplitude (X i) α m (s i) (c i) * capRow a b M m m (s i) (c i) (w i) n
  have hp : ∀ᶠ i in atTop, P m i ∧ Weight (capPeriod M m.factorial m) (V i) := by
    filter_upwards [hq,hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1,
      ((split_grows hα).comp hX).eventually_ge_atTop m] with i hi hi' hx hl hz
    have hqm (j) : (c i j).q ≤ m := Nat.cast_le (α:=ℝ) |>.mp ((hi j).trans hm)
    exact ⟨⟨hz,hqm⟩, (capRow_weight a b m (s:=s i) (hw i) hqm).scale
      (capAmplitude_bound (ampProduct_bound hx hα hl hi' _) m)⟩
  constructor
  · exact log_local_decay ha hX hH hh (capPeriod_pos hM m.factorial_pos m)
      (hp.mono fun _ hi => hi.2) (A:=A) (hc.mono fun _ hi j => (hi j).1.2) hb C
  exact hp.mono fun i hi => ⟨hi.1,phaseRow_bound hi.2 (logPhase a b (fun j => (c i j).t))⟩

end
end AffineElliott
end
