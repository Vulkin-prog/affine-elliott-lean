module

public import AffineElliott.FreeModel

/-! # Exact conversion of distinct splitting points to a common one -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace GeneralSite
variable {x z y : ℝ} {s : GeneralSite} {c : Candidate}

theorem middle_disk (s : GeneralSite) (z : ℝ) (c : Candidate) {n : ℕ} (hn : 0 < n) :
    ‖s.middle z c.H n‖ ≤ 1 := by
  rw [middle,middlePart,observe,norm_mul]
  apply disk_weight_mul ((s.mult.ratio c.phase).2.1 _ (parts_pos _ (parts_pos _ hn).2).1)
    (norm_nonneg _)
  rw [ratio,norm_mul,RCLike.norm_conj,c.phase.2 _ (parts_pos _ hn).2,mul_one]
  exact s.bounded _ (parts_pos _ hn).2

/-- Average with the actual count as denominator for the auxiliary test. -/
def sampleMean (s : GeneralSite) (x z : ℝ) (c : Candidate) :=
  (∑ n ∈ Ioc 0 ⌊x⌋₊, s.middle z c.H n) / (⌊x⌋₊:ℂ)

theorem sampleMean_disk (s : GeneralSite) (x z : ℝ) (c : Candidate) :
    ‖s.sampleMean x z c‖ ≤ 1 := by
  rw [sampleMean,norm_div,Complex.norm_natCast]
  by_cases he : ⌊x⌋₊ = 0
  · simp [he]
  rw [div_le_iff₀ (by positivity),one_mul]
  simpa using norm_sum_le_of_le (Ioc 0 ⌊x⌋₊) (n:=fun _ => (1:ℝ))
    (fun n hn => s.middle_disk z c (mem_Ioc.mp hn).1)

/-- For the larger splitting point, remove the new primes from the
error by making the multiplicative function equal to the twist there.
An auxiliary rough-part mark carries exactly the old scalar. -/
def rebase (s : GeneralSite) (x z : ℝ) (c : Candidate) : GeneralSite :=
  ⟨x,s.model z c.H,fun n => s.sampleMean x z c * c.H n,s.model_disk z c,
    fun n hn => by rw [norm_mul,c.phase.2 _ hn,mul_one];exact sampleMean_disk ..⟩

theorem rebase_admissible (s : GeneralSite) (z : ℝ) (c : Candidate) (hx : 0 < x) :
    (s.rebase x z c).admissible x 1 := by
  rw [admissible,rpow_one,exp_log hx]
  exact ⟨le_rfl,le_rfl⟩

theorem rebase_middle (s : GeneralSite) (c : Candidate) (hz : z ≤ y) (hy : y ≤ x)
    {n : ℕ} (hn : 0 < n) :
    (s.rebase x z c).middle y c.H n = s.sampleMean x z c := by
  have hr := (parts_pos y hn).2
  have he : smooth z (rough y n) = 1 := by
    rw [← min_eq_left hz,← smooth_smooth z y hr,smooth_rough _ hn,smooth_one]
  have hi : ratio (s.rebase x z c).f c.H (smooth x (rough y n)) = 1 := by
    rw [show (s.rebase x z c).f = (s.freeze z c).f from rfl,
      freeze_ratio _ _ _ (parts_pos x hr).1,lowPart,smooth_smooth _ _ hr,min_eq_left (hz.trans hy),
      he,(s.mult.ratio c.phase).1]
  rw [middle,middlePart,observe,show (s.rebase x z c).cutoff = x from rfl,hi,one_mul]
  change s.sampleMean x z c * c.H (rough x n) * conj (c.H (rough x n)) = _
  rw [mul_assoc,c.phase.cancel (parts_pos x hn).2,mul_one]

theorem rebase_amplitude (s : GeneralSite) (c : Candidate) (hx : 1 ≤ x) (hz : z ≤ y) (hy : y ≤ x) :
    (s.rebase x z c).amplitude x y c.H = s.amplitude x z c.H := by
  have hn := Nat.le_floor (by simpa using hx : ((1:ℕ):ℝ) ≤ x)
  have he : (⌊x⌋₊:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [amplitude,tmean_zero,sum_congr rfl (g:=fun _ => s.sampleMean x z c)
    (fun _ h => rebase_middle _ _ hz hy (mem_Ioc.mp h).1),sum_const,Nat.card_Ioc,Nat.sub_zero,
    nsmul_eq_mul,sampleMean,mul_div_cancel₀ _ he,amplitude,tmean_zero]

theorem rebase_part (s : GeneralSite) (c : Candidate) (x : ℝ) (hz : z ≤ y) :
    (s.rebase x z c).finitePart c y = s.finitePart c z := by
  funext n
  rw [finitePart,finitePart,lowPart,show (s.rebase x z c).f = (s.freeze z c).f from rfl]
  by_cases hn : n = 0
  · simp [hn,lowPart,smooth,((s.freeze z c).mult.ratio c.phase).1,(s.mult.ratio c.phase).1]
  have hp := Nat.pos_of_ne_zero hn
  rw [freeze_ratio _ _ _ (parts_pos y hp).1,lowPart,smooth_smooth _ _ hp,min_eq_left hz,lowPart]

theorem rebase_approx (s : GeneralSite) (c : Candidate) (hx : 1 ≤ x) (hz : z ≤ y) (hy : y ≤ x) :
    (s.rebase x z c).approx x y c.H = s.approx x z c.H := by
  funext n
  rw [approx,approx,rebase_amplitude _ _ hx hz hy]
  change _ * siteKernel (s.freeze z c) c y n = _ * siteKernel s c z n
  rw [freeze_kernel,min_eq_left hz]

end GeneralSite

end
end AffineElliott
end
