module

public import Chowla.Projection.Point
public import Chowla.Tuning.Slow
public import Chowla.Ladder.Native

/-! # Transferring the uniform estimates to the real row -/
@[expose] public noncomputable section
open Finset Filter
namespace Chowla.Projection
open Levels Ladder Wave Law Tuning

/-- A row family may have arbitrary real reference scales. -/
def UniformLocal (X : ℕ → ℝ) (s : ℕ → Signal) (W : Waves) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, ∀ a b : ℝ, 0 < a → 0 < b →
    ∀ᶠ i in atTop, ∀ x : ℕ, a*X i ≤ x → (x:ℝ) ≤ b*X i → @Ladder.mean (s i) W x h ≤ ε

variable {X : ℕ → ℝ} {s : ℕ → Signal} {z : ℕ → ℕ → ℂ}
    {a b ε : ℝ} {A : Source} {W : Waves}

theorem uniform_of_arrays (hs : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays)
    (h : LocalDecay A) : UniformLocal X s A.system := by
  intro ε he
  obtain ⟨D,hD⟩ := h ε he
  have ht : Tendsto X atTop atTop := base_large.comp hs
  filter_upwards [eventually_ge_atTop D] with h hh a b ha hb
  filter_upwards [hs.eventually (comparable hD ha hb),
    (ht.const_mul_atTop ha).eventually_ge_atTop (h:ℝ)] with i hi hx x hl hu
  exact hi _ hl hu x h rfl hh (by exact_mod_cast hx.trans hl)

lemma total_drift (hX : Tendsto X atTop atTop) (hs : Slow X z)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) (h : ℕ) :
    ∀ᶠ i in atTop, ∀ x : ℕ, a*X i ≤ x → (x:ℝ) ≤ b*X i →
      (∑ u ∈ Ico x (2*x), drift (z i) u h) ≤ (x:ℝ)*h*ε := by
  filter_upwards [(range h).eventually_all.mpr
      (fun j _ => hs j (2*b) (by positivity) (ε*a) (by positivity)),
      hX.eventually_gt_atTop 0] with i hi hx x hl hu
  have hpos : 0 < x := by
    have : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) hl
    exact_mod_cast this
  simp only [drift,sum_Ico_eq_sum_range (fun n => ‖z i n - z i _‖),Nat.add_sub_cancel_left]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => ε*x) (fun j hj => ?_)).trans (by simp; exact le_of_eq (by ring))
  have h₁ := hi j hj (2*x) (by push_cast; linarith)
  refine (sum_le_sum_of_subset_of_nonneg (s := Ico x (2*x)) (t := Ioc 0 (2*x))
    (f := fun u => ‖z i (u+j) - z i u‖)
    (by intro n hn; simp only [mem_Ico] at hn; exact mem_Ioc.mpr ⟨hpos.trans_le hn.1,hn.2.le⟩)
    (fun _ _ _ => norm_nonneg _)).trans (h₁.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl he.le

theorem projected_local (hs : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays)
    (hz : ∀ i n, ‖z i n‖ = 1) (hsl : Slow X z) (hh : LocalDecay A) :
    UniformLocal X (fun i => realSignal (read (s i) (z i)) (read_unit (s i) (hz i))) A.system := by
  intro ε he
  have hd : 0 < ε/3 := by positivity
  have ht : Tendsto X atTop atTop := base_large.comp hs
  filter_upwards [uniform_of_arrays hs hh _ hd,uniform_of_arrays (mirror_tendsto hs) hh _ hd,
    eventually_gt_atTop 0] with h h₁ h₂ hp a b ha hb
  filter_upwards [h₁ a b ha hb,h₂ a b ha hb,total_drift ht hsl ha hb hd h,
    ht.eventually_gt_atTop 0] with i hi hi' hv ht' x hl hu
  have hx : 0 < (x:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hxh : 0 < (x:ℝ)*h := by positivity
  have h₃ := (div_le_iff₀ hxh).mp (hi x hl hu)
  have h₄ := (div_le_iff₀ hxh).mp (hi' x hl hu)
  apply (div_le_iff₀ hxh).mpr
  refine (sum_le_sum (s := Ico x (2*x)) fun u _ => projected_peak (s i) (hz i) A.system u h).trans ?_
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [h₃,h₄,hv x hl hu]

end Chowla.Projection
