module

public import AffineElliott.Jets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A nonstationary integral estimate without monotone derivatives -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory intervalIntegral
variable {I : Finset ℕ} {X L U V x : ℝ} {n : ℕ} {φ f g : ℝ → ℝ}

def slopeFactor (f : ℝ → ℝ) (x : ℝ) := (f x:ℂ)*Complex.I

def waveBoundary (φ f : ℝ → ℝ) (x : ℝ) := wave φ x / slopeFactor f x

def waveDrift (φ f g : ℝ → ℝ) (x : ℝ) := wave φ x * slopeFactor g x / (slopeFactor f x)^2

theorem slopeFactor_norm (f : ℝ → ℝ) (x : ℝ) : ‖slopeFactor f x‖ = |f x| := by
  simp [slopeFactor]

theorem boundary_norm (hl : 0 < L) (he : L ≤ |f x|) (φ : ℝ → ℝ) :
    ‖waveBoundary φ f x‖ ≤ 1/L := by
  rw [waveBoundary,norm_div,wave_norm,slopeFactor_norm]
  exact one_div_le_one_div_of_le hl he

theorem drift_norm (hl : 0 < L) (he : L ≤ |f x|) (hg : |g x| ≤ V) (φ : ℝ → ℝ) :
    ‖waveDrift φ f g x‖ ≤ V/L^2 := by
  rw [waveDrift,norm_div,norm_pow,norm_mul,wave_norm,one_mul,slopeFactor_norm,slopeFactor_norm]
  exact div_le_div₀ (le_trans (abs_nonneg _) hg) hg (by positivity) (by gcongr)

theorem waveBoundary_deriv (hf : HasDerivAt φ (f x) x) (hg : HasDerivAt f (g x) x)
    (h : 0 < |f x|) :
    HasDerivAt (waveBoundary φ f) (wave φ x - waveDrift φ f g x) x := by
  have hn : slopeFactor f x ≠ 0 := norm_pos_iff.mp ((slopeFactor_norm f x).symm ▸ h)
  have hd : HasDerivAt (slopeFactor f) (slopeFactor g x) x := hg.ofReal_comp.mul_const _
  have hw : HasDerivAt (wave φ) (wave φ x * slopeFactor f x) x := hasDerivAt_wave hf
  have he : wave φ x - waveDrift φ f g x =
      (wave φ x * slopeFactor f x * slopeFactor f x - wave φ x * slopeFactor g x) /
        (slopeFactor f x)^2 := by
    unfold waveDrift
    field_simp
  rw [he]
  exact hw.div hd hn

theorem waveDrift_continuous (hf : HasDerivAt φ (f x) x) (hg : HasDerivAt f (g x) x)
    (hc : ContinuousAt g x) (h : 0 < |f x|) : ContinuousAt (waveDrift φ f g) x := by
  have hn : slopeFactor f x ≠ 0 := norm_pos_iff.mp (by rwa [slopeFactor_norm])
  have hd : ContinuousAt (slopeFactor f) x := hg.ofReal_comp.continuousAt.mul continuousAt_const
  have he : ContinuousAt (slopeFactor g) x := hc.ofReal.mul continuousAt_const
  exact ((hasDerivAt_wave hf).continuousAt.mul he).div (hd.pow 2) (pow_ne_zero _ hn)

theorem cell_span (hn : n ∈ I) {x : ℝ} (h : x ∈ Set.uIcc (n:ℝ) (n+1)) : Cells I x := by
  rw [Set.uIcc_of_le (by simp)] at h
  exact ⟨n,hn,h⟩

theorem cell_nonstationary (hn : n ∈ I) (hl : 0 < L)
    (hf : Differentiates I φ f) (hg : Differentiates I f g)
    (he : ∀ x, Cells I x → ContinuousAt g x ∧ L ≤ |f x| ∧ |g x| ≤ V) :
    ‖(∫ x in (n:ℝ)..(n+1:ℝ), wave φ x) -
      (waveBoundary φ f (n+1:ℕ) - waveBoundary φ f n)‖ ≤ V/L^2 := by
  have hw : ContinuousOn (wave φ) (Set.uIcc (n:ℝ) (n+1)) :=
    fun x hx => (hasDerivAt_wave (hf x (cell_span hn hx))).continuousAt.continuousWithinAt
  have hd : ContinuousOn (waveDrift φ f g) (Set.uIcc (n:ℝ) (n+1)) := by
    intro x hx
    have h := cell_span hn hx
    exact (waveDrift_continuous (hf _ h) (hg _ h) (he _ h).1
      (hl.trans_le (he _ h).2.1)).continuousWithinAt
  have hs : ∀ x ∈ Set.uIcc (n:ℝ) (n+1),
      HasDerivAt (waveBoundary φ f) ((wave φ - waveDrift φ f g) x) x := by
    intro x hx
    have h := cell_span hn hx
    exact waveBoundary_deriv (hf _ h) (hg _ h) (hl.trans_le (he _ h).2.1)
  have ht := integral_eq_sub_of_hasDerivAt hs ((hw.sub hd).intervalIntegrable)
  simp only [Pi.sub_apply] at ht
  rw [integral_sub hw.intervalIntegrable hd.intervalIntegrable] at ht
  rw [Nat.cast_add,Nat.cast_one,← ht,sub_sub_cancel]
  have hb : ∀ x ∈ Set.uIoc (n:ℝ) (n+1), ‖waveDrift φ f g x‖ ≤ V/L^2 := by
    intro x hx
    have h := he _ (cell_span hn (Set.uIoc_subset_uIcc hx))
    exact drift_norm hl h.2.1 h.2.2 φ
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by simp)

theorem Jet.integral (hi : InScale X I) (hφ : Jet I φ 0 L U V) (hl : 0 < L) :
    ‖cellIntegral φ I‖ ≤ 2/L + I.card * (V/L^2) := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h,cellIntegral]; positivity
  rw [Jet] at hφ
  obtain ⟨f,g,hf,hg,he⟩ := hφ
  let A (n : ℕ) := waveBoundary φ f n
  have hs : ‖cellIntegral φ I - (∑ n ∈ I, (A (n+1) - A n))‖ ≤ I.card * (V/L^2) := by
    rw [cellIntegral,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    exact (sum_le_card_nsmul _ _ _ (fun _ hn => cell_nonstationary hn hl hf hg
      (fun x hx => ⟨(he x hx).1,(he x hx).2.1,(he x hx).2.2.2⟩))).trans_eq (by rw [nsmul_eq_mul])
  obtain ⟨a,b,hab,hI⟩ := hi.endpoints h
  have hl' : Cells I a := cell_left (by rw [hI]; exact mem_Ico.mpr ⟨le_rfl,hab⟩)
  have hr : Cells I b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [Nat.cast_succ]
    exact cell_right (by rw [hI]; exact mem_Ico.mpr ⟨by omega,by omega⟩)
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_comm]
  refine add_le_add ?_ hs
  rw [hI,sum_Ico_sub A hab.le]
  exact (norm_sub_le _ _).trans
    ((add_le_add (boundary_norm hl (he _ hr).2.1 φ) (boundary_norm hl (he _ hl').2.1 φ)).trans_eq
      (by ring))

end
end AffineElliott
end
