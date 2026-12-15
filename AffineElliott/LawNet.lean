module

public import AffineElliott.ScoreMajorant

/-! # Simultaneous finite word approximations including arbitrary phases -/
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

open Chowla
open Chowla.Direct (NativeWord)
attribute [local instance] Direct.Geometry.lie Direct.Geometry.algebra Direct.Geometry.topology
  Direct.Geometry.topologicalAdd Direct.Geometry.continuousSMul Direct.Geometry.hausdorff

def Dictionary (d : ℕ) (Q : ℝ) (P : ℕ) (δ : ℝ) (D : Finset (ℕ → ℂ)) :=
  D.Nonempty ∧ (∀ w ∈ D, ∀ v, ‖w v‖ ≤ 1) ∧
    ∀ w, NativeWord d Q w → ∀ z : ℂ, ‖z‖ = 1 →
      ∃ a ∈ D, ∀ v < P, ‖z*w v - a v‖ ≤ δ

theorem dictionary_exists (hd : 1 ≤ d) (hQ : 0 ≤ Q) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℕ in atTop, ∃ D, Dictionary d Q P δ D ∧
      log D.card ≤ C * log P := by
  let η := min (δ/2) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  obtain ⟨A,⟨R,hR,hA⟩,ha⟩ := cover_native (j:=d) hQ hη
  obtain ⟨C,hC,hnet⟩ := (hA.bounds hd hR).atomNet
  refine ⟨2*C,by positivity,?_⟩
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hl.eventually_ge_atTop (1+log (1/η))] with P hP hl'
  obtain ⟨D,hD,hc,hm,hf⟩ := hnet P hP η hη (min_le_right ..)
  refine ⟨D,⟨hD,fun w hw => A.system.bound (hm _ hw),?_⟩,?_⟩
  · intro w hw z hz
    have hw' : NativeWord d Q (fun n => conj (w n)) := by
      obtain ⟨r,b,T,hT,hb,rfl⟩ := hw
      exact ⟨r,b,T.conjugate,hT,hb,rfl⟩
    obtain ⟨v,hv,he⟩ := ha _ hw'
    simp only [starRingEnd_self_apply] at he
    obtain ⟨a,ha',hc'⟩ := hf _
      (A.mem_system ((Chowla.Wave.Source.mem_piece hv).phase hz))
    refine ⟨a,ha',fun n hn => ?_⟩
    apply (norm_sub_le_norm_sub_add_norm_sub _ (z*v n) _).trans
    rw [← mul_sub,norm_mul,hz,one_mul,norm_sub_rev (z*v n)]
    exact (add_le_add (he _) (hc' n hn)).trans (by
      have : η ≤ δ/2 := min_le_left ..
      linarith)
  · refine hc.trans ?_
    unfold Chowla.Direct.size
    nlinarith [mul_le_mul_of_nonneg_left hl' hC.le]

theorem rotate_exact (z : ℂ) : ∃ a : ℂ, ‖a‖ = 1 ∧ (a*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1,norm_one,by simp [hz]⟩
  refine ⟨rotateToReal z,?_,rotate_re _⟩
  rw [rotateToReal,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_of_nonneg
    (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

theorem linear_close (T : Slice Ω) {a b : ℕ → ℂ} (hu : ∀ v y, 0 ≤ u v y)
    (h : ∀ v < P, ‖a v-b v‖ ≤ δ) (y : Ω) :
    ‖linear T u P a y - linear T u P b y‖ ≤ δ * total u P y := by
  unfold linear total
  rw [← sum_sub_distrib,mul_sum]
  refine norm_sum_le_of_le _ (fun v hv => ?_)
  rw [← mul_sub,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hu v y),
    norm_mul,mul_comm δ]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) (T.disk v y)).trans (h v (mem_range.mp hv))) (hu v y)

theorem Dictionary.dominate (h : Dictionary d Q P δ D) (T : Slice Ω)
    (hu : ∀ v y, 0 ≤ u v y) (ht : 0 < t) {w : ℤ → ℂ} (hw : NativeWord d Q w) (y : Ω) :
    t * ‖linear T u P (fun v => w v) y‖ ≤
      log D.card + t^2/2*energy u P y + mixture T u P t D y + (t*δ)*total u P y := by
  obtain ⟨z,hz,he⟩ := rotate_exact (linear T u P (fun v => w v) y)
  obtain ⟨a,ha,hv⟩ := h.2.2 w hw z hz
  have he' : z * linear T u P (fun v => w v) y = linear T u P (fun v => z*w v) y := by
    unfold linear
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he'] at he
  have hc := linear_close T (a:=fun v => z*w v) hu hv y
  have h' := (Complex.re_le_norm _).trans hc
  rw [Complex.sub_re,he] at h'
  have hl := linear_le T u P t h.2.1 ha y
  linarith [mul_le_mul_of_nonneg_left h' ht.le]

end LimitLaw

end
end AffineElliott
end
