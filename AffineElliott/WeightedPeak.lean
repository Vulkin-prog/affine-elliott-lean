module

public import AffineElliott.LawNet

/-! # Measurability and domination of the nilsequence supremum -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open MeasureTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Slice Ω} {A B : Set ℚ} {U V : Set Ω} {q : ℚ} {k : ℕ}
  {j : Fin k → ℚ} {c : Fin k → Bool} {f : Ω → ℂ}
variable {u : ℕ → Ω → ℝ} {w : ℕ → ℂ} {t δ : ℝ} {P : ℕ} {D : Finset (ℕ → ℂ)}
  {d : ℕ} {Q : ℝ}

open Chowla.Direct (NativeWord)

def values (d : ℕ) (Q : ℝ) (P : ℕ) (x : ℕ → ℂ) : Set ℝ :=
  insert 0 {r | ∃ w, NativeWord d Q w ∧ ‖∑ v ∈ range P, x v * w v‖ = r}

def peak (d : ℕ) (Q : ℝ) (P : ℕ) (x : ℕ → ℂ) :=
  sSup (values d Q P x)

theorem values_bdd (d : ℕ) (Q : ℝ) (P : ℕ) (x : ℕ → ℂ) :
    BddAbove (values d Q P x) := by
  refine ⟨∑ v ∈ range P, ‖x v‖,?_⟩
  rintro _ (rfl|⟨w,hw,rfl⟩)
  · exact sum_nonneg fun _ _ => norm_nonneg _
  exact norm_sum_le_of_le _ fun v _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw.bound _)

theorem peak_nonneg (d : ℕ) (Q : ℝ) (P : ℕ) (x : ℕ → ℂ) :
    0 ≤ peak d Q P x := le_csSup (values_bdd ..) (Set.mem_insert ..)

theorem peak_sub (d : ℕ) (Q : ℝ) (P : ℕ) (x y : ℕ → ℂ) :
    peak d Q P x - peak d Q P y ≤ ∑ v ∈ range P, ‖x v-y v‖ := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le ⟨_,Set.mem_insert ..⟩
  rintro _ (rfl|⟨w,hw,rfl⟩)
  · exact add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (peak_nonneg ..)
  have he : ‖∑ v ∈ range P, y v*w v‖ ≤ peak d Q P y :=
    le_csSup (values_bdd ..) (Set.mem_insert_of_mem _ ⟨w,hw,rfl⟩)
  apply (norm_le_norm_sub_add _ _).trans (add_le_add _ he)
  rw [← sum_sub_distrib]
  exact norm_sum_le_of_le _ fun v _ => by
    rw [← sub_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw.bound _)

theorem continuous_peak (d : ℕ) (Q : ℝ) (P : ℕ) : Continuous (peak d Q P) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have he : Continuous (fun y : ℕ → ℂ => ∑ v ∈ range P, ‖y v - x v‖) := by fun_prop
  have hh := he.tendsto x
  simp only [sub_self,norm_zero,sum_const_zero] at hh
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hh
  filter_upwards with y
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨peak_sub ..,by simpa only [norm_sub_rev (x _)] using peak_sub d Q P x y⟩

/-- The unnormalized supremum. Normalization is applied to the integral. -/
def maximum (T : Slice Ω) (u : ℕ → Ω → ℝ) (d : ℕ) (Q : ℝ) (P : ℕ) (y : Ω) :=
  peak d Q P (fun v => (u v y:ℂ) * T.letter v y)

theorem maximum_measurable (T : Slice Ω) (hu : ∀ v, Measurable[field T ∅] (u v))
    (d : ℕ) (Q : ℝ) (P : ℕ) : Measurable (maximum T u d Q P) :=
  (continuous_peak d Q P).measurable.comp
    (Measurable.of_eval (f:=fun y v => (u v y:ℂ) * T.letter v y)
      fun v => (Complex.continuous_ofReal.measurable.comp
        ((hu v).mono (field_le T ∅) le_rfl)).mul (T.coord v))

theorem Dictionary.maximum_le (h : Dictionary d Q P δ D) (T : Slice Ω)
    (hu : ∀ v y, 0 ≤ u v y) (ht : 0 < t) (hδ : 0 < δ) (y : Ω) :
    t * maximum T u d Q P y ≤
      log D.card + t^2/2 * energy u P y + mixture T u P t D y + (t*δ)*total u P y := by
  have hc : 1 ≤ (D.card:ℝ) := by exact_mod_cast card_pos.mpr h.1
  have hh := Real.log_nonneg hc
  have he : 0 ≤ energy u P y := sum_nonneg fun _ _ => sq_nonneg _
  have hm := mixture_nonneg T u P t h.2.1 y
  have hw : 0 ≤ total u P y := sum_nonneg fun _ _ => hu _ _
  apply (le_div_iff₀' ht).mp
  apply csSup_le ⟨_,Set.mem_insert ..⟩
  rintro _ (rfl|⟨w,hw',rfl⟩)
  · positivity
  · apply (le_div_iff₀' ht).mpr
    simpa only [linear,mul_assoc] using h.dominate T hu ht hw' y

end LimitLaw

end
end AffineElliott
end
