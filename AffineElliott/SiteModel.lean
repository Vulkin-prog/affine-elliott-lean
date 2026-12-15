module

public import AffineElliott.TruncatedPhase
public import AffineElliott.UnitMask
public import AffineElliott.Missing

/-! # The single-site model and its exact convolution identities -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable (s : PhaseSite) {X z : ℝ} {H : ℕ → ℂ} {n d : ℕ}

def PhaseSite.model (z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  H n * lowPart z (ratio s.f H) n

def PhaseSite.middle (z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  middlePart z s.cutoff (ratio s.f H) n * observe s.cutoff (ratio s.B H) n

def PhaseSite.amplitude (X z : ℝ) (H : ℕ → ℂ) := tmean 0 X (s.middle z H)

def PhaseSite.centered (X z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  lowPart z (ratio s.f H) n * center X (s.middle z H) n

def PhaseSite.approx (X z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  s.amplitude X z H * positivePart (s.model z H) n

def PhaseSite.residual (X z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  (s.value n - s.approx X z H n) / 2

theorem PhaseSite.model_phase (z : ℝ) (hH : Phase H) : Phase (s.model z H) :=
  hH.mul (low_phase z (ratio_phase s.phase hH))

theorem PhaseSite.model_small (hH : Phase H) (hd : 0 < d) (hz : (d:ℝ) ≤ z) :
    s.model z H d = s.f d := by
  rw [PhaseSite.model,lowPart,smooth_of_le hd hz,ratio_mul _ hH hd]

theorem PhaseSite.model_large (hH : Phase H) {p : ℕ} (hp : p.Prime) (hz : z < p) :
    s.model z H p = H p := by
  rw [PhaseSite.model,low_prime (ratio_phase s.phase hH) z hp,ite_eq_right (not_le.mpr hz),mul_one]

theorem PhaseSite.ratio_bound (hH : Phase H) (n : ℕ) (hn : 0 < n) : ‖ratio s.B H n‖ ≤ 1 := by
  rw [ratio,norm_mul,Complex.norm_conj,hH.2 _ hn,mul_one]
  exact s.bounded _ hn

theorem PhaseSite.middle_bound (z : ℝ) (hH : Phase H) (n : ℕ) (hn : 0 < n) :
    ‖s.middle z H n‖ ≤ 1 := by
  rw [PhaseSite.middle,norm_mul,(middle_phase z _ (ratio_phase s.phase hH)).2 _ hn,one_mul]
  exact s.ratio_bound hH _ (parts_pos _ hn).2

theorem PhaseSite.amplitude_bound (z : ℝ) (hH : Phase H) (hX : 0 < X) :
    ‖s.amplitude X z H‖ ≤ 1 := tmean_bound 0 hX (s.middle_bound z hH)

theorem PhaseSite.middle_flat (hzy : z ≤ s.cutoff) (H : ℕ → ℂ) :
    FlatOn z (s.middle z H) := by
  intro d hd h n hn
  rw [PhaseSite.middle,AffineElliott.middle_flat _ _ _ d hd h n hn,observe_flat hzy _ d hd h n hn]
  rfl

theorem PhaseSite.middle_convolution (z : ℝ) (hH : Phase H) :
    Convolves (diffCoeff (middlePart z s.cutoff (ratio s.f H)))
      (observe s.cutoff (ratio s.B H)) (s.middle z H) := by
  have hf := ratio_phase s.phase hH
  refine flat_convolution (middle_phase _ _ hf) ?_ (observe_flat le_rfl _)
  intro p hp h
  rw [middle_prime hf _ _ hp,ite_eq_right (fun k => not_le.mpr h k.2)]

theorem PhaseSite.low_convolution (X : ℝ) (hH : Phase H) (hzy : z ≤ s.cutoff) :
    Convolves (diffCoeff (lowPart z (ratio s.f H)))
      (center X (s.middle z H)) (s.centered X z H) := by
  have hf := ratio_phase s.phase hH
  refine flat_convolution (low_phase z hf) (y:=z) ?_ ?_
  · intro p hp h
    rw [low_prime hf z hp,ite_eq_right (not_le.mpr h)]
  intro d hd h n hn
  rw [center,s.middle_flat hzy H d hd h n hn]
  rfl

theorem PhaseSite.centered_mul (X : ℝ) (hH : Phase H) (hzy : z ≤ s.cutoff)
    (hd : 0 < d) (hz : (d:ℝ) ≤ z) (hn : 0 < n) :
    s.centered X z H (d*n) = ratio s.f H d * s.centered X z H n := by
  rw [PhaseSite.centered,PhaseSite.centered,(low_phase z (ratio_phase s.phase hH)).1.2.2 _ _ hd hn,
    center,s.middle_flat hzy H d hd (smooth_of_le hd hz) n hn,lowPart,smooth_of_le hd hz,mul_assoc]
  rfl

theorem PhaseSite.reassemble (hH : Phase H) (hzy : z ≤ s.cutoff) (hn : 0 < n) :
    s.value n = H n * (lowPart z (ratio s.f H) n * s.middle z H n) := by
  obtain ⟨ha,hb⟩ := parts_pos s.cutoff hn
  simp only [PhaseSite.value,marked,positivePart,ite_eq_right hn.ne',PhaseSite.middle,observe,
    ← mul_assoc (lowPart _ _ _),← low_split (ratio_phase s.phase hH) hzy hn]
  rw [← split_input hH.1.disk s.cutoff hn,mul_mul_mul_comm (H _),ratio_mul _ hH ha,
    ratio_mul _ hH hb]

theorem PhaseSite.residual_eq (X : ℝ) (hH : Phase H) (hzy : z ≤ s.cutoff) (hn : 0 < n) :
    s.residual X z H n = H n * s.centered X z H n / 2 := by
  rw [PhaseSite.residual,s.reassemble hH hzy hn,PhaseSite.approx,positivePart,
    ite_eq_right hn.ne',PhaseSite.model,PhaseSite.centered,center,PhaseSite.amplitude]
  ring

end
end AffineElliott
end
