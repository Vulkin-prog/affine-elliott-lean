module

public import AffineElliott.Splice

/-! # Exact formula for one general model factor as a mean along spliced inputs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable (s : GeneralSite) {X z : ℝ} {H : ℕ → ℂ} {n d : ℕ}

def PhaseSite.general (r : PhaseSite) : GeneralSite :=
  ⟨r.cutoff,r.f,r.B,r.phase.1.disk,r.bounded⟩

def GeneralSite.model (s : GeneralSite) (z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  H n * lowPart z (ratio s.f H) n

def GeneralSite.middle (s : GeneralSite) (z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  middlePart z s.cutoff (ratio s.f H) n * observe s.cutoff (ratio s.B H) n

def GeneralSite.amplitude (s : GeneralSite) (X z : ℝ) (H : ℕ → ℂ) :=
  tmean 0 X (s.middle z H)

def GeneralSite.approx (s : GeneralSite) (X z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  s.amplitude X z H * positivePart (s.model z H) n

def spliceTwist (z : ℝ) (H : ℕ → ℂ) (n d : ℕ) :=
  H (rough z n) * conj (H (rough z d))

def GeneralSite.spliced (s : GeneralSite) (z : ℝ) (H : ℕ → ℂ) (n d : ℕ) :=
  s.value (splice z n d) * spliceTwist z H n d

theorem GeneralSite.model_exact (z : ℝ) (hH : Phase H) (hn : 0 < n) :
    s.model z H n = s.f (smooth z n) * H (rough z n) := by
  rw [model,lowPart,← split_input hH.1.disk z hn,mul_right_comm,
    ratio_mul _ hH (parts_pos z hn).1]

theorem GeneralSite.middle_exact (hz : z ≤ s.cutoff) (hH : Phase H) (hd : 0 < d) :
    s.middle z H d = s.f (smooth s.cutoff d / smooth z d) * s.B (rough s.cutoff d) *
      conj (H (rough z d)) := by
  rw [middle,middlePart,observe,ratio,ratio,smooth_ratio hz hd,
    ← split_input hH.1.disk s.cutoff (parts_pos z hd).2,rough_nested hz hd,map_mul]
  ring

theorem GeneralSite.amplitude_exact (X : ℝ) (hz : z ≤ s.cutoff) (hH : Phase H) :
    s.amplitude X z H =
      (∑ d ∈ Ioc 0 ⌊X⌋₊, s.f (smooth s.cutoff d / smooth z d) * s.B (rough s.cutoff d) *
        conj (H (rough z d))) / X := by
  rw [amplitude,tmean_zero]
  exact congrArg (· / (X:ℂ)) (sum_congr rfl fun _ hd =>
    s.middle_exact hz hH (mem_Ioc.mp hd).1)

theorem GeneralSite.spliced_exact (hz : z ≤ s.cutoff) (hH : Phase H)
    (hn : 0 < n) (hd : 0 < d) :
    s.spliced z H n d = s.middle z H d * s.model z H n := by
  rw [spliced,spliceTwist,s.value_splice hz hn hd,s.middle_exact hz hH hd,
    s.model_exact z hH hn,smooth_ratio hz hd]
  ring

theorem GeneralSite.approx_splice (X : ℝ) (hz : z ≤ s.cutoff) (hH : Phase H) (hn : 0 < n) :
    s.approx X z H n = (∑ d ∈ Ioc 0 ⌊X⌋₊, s.spliced z H n d) / X := by
  rw [approx,positivePart,ite_eq_right hn.ne',amplitude,tmean_zero,div_mul_eq_mul_div,sum_mul]
  exact congrArg (· / (X:ℂ)) (sum_congr rfl fun _ hd =>
    (s.spliced_exact hz hH hn (mem_Ioc.mp hd).1).symm)

theorem GeneralSite.amplitude_bound (hx : 0 < X) (hz : z ≤ s.cutoff) (hH : Phase H) :
    ‖s.amplitude X z H‖ ≤ 1 := by
  apply tmean_bound 0 hx
  intro n hn
  rw [s.middle_exact hz hH hn,smooth_ratio hz hn,norm_mul,Complex.norm_conj,hH.2 _ (parts_pos z hn).2,
    mul_one,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (s.bounded _ (parts_pos _ hn).2)).trans
    (s.mult.2.1 _ (parts_pos _ (parts_pos z hn).2).1)

theorem GeneralSite.approx_bound (hx : 0 < X) (hz : z ≤ s.cutoff)
    (hH : Phase H) (hn : 0 < n) : ‖s.approx X z H n‖ ≤ 1 := by
  rw [approx,positivePart,ite_eq_right hn.ne',norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (s.amplitude_bound hx hz hH)).trans
  rw [s.model_exact z hH hn,norm_mul,hH.2 _ (parts_pos z hn).2,mul_one]
  exact s.mult.2.1 _ (parts_pos z hn).1

theorem GeneralSite.spliced_bound (z : ℝ) (hH : Phase H) (hn : 0 < n) (hd : 0 < d) :
    ‖s.spliced z H n d‖ ≤ 1 := by
  rw [spliced,spliceTwist,norm_mul,norm_mul,Complex.norm_conj,hH.2 _ (parts_pos z hn).2,
    hH.2 _ (parts_pos z hd).2,one_mul,mul_one]
  exact s.bound _

end
end AffineElliott
end
