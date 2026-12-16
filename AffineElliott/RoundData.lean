module

public import AffineElliott.RoundingRoom
public import AffineElliott.WindowStability

/-! # Compare real bands with admissible integer parameters -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (mem_primes)
variable {x z p q h a b B C E δ η : ℝ} {S : Finset ℕ} {k m j : ℕ}

namespace Rounding
variable {N : ℕ}

theorem drift_bound {v Y A : ℝ} (hz : 1 ≤ R z) (hv : 0 < v)
    (hm : 1/(R z)^5 ≤ Y) (hd : A ≤ 4/v) :
    A ≤ (4*(R z)^5/v)*Y := by
  have hz' := zero_lt_one.trans_le hz
  apply hd.trans
  exact (show 4/v = 4*(R z)^5/v * (1/(R z)^5) by field_simp).le.trans
    (mul_le_mul_of_nonneg_left hm (by positivity))

theorem data (t : Room x z a B C) (w : RealParameters x z p q h S a b B C)
    (hb : 1000000 ≤ b) (hB : b ≤ B) :
    ∃ V, Parameters x z ⌊p⌋₊ ⌈q⌉₊ (length h) V (a/2) b (B+1) (C+stretch) ∧
      0 < h ∧ h ≤ length h ∧ (length h:ℝ) ≤ z ∧ (length h:ℝ) ≤ stretch*h ∧
      ∀ j : ℕ, Mean (fun n => joint S (band q) j n - joint V (Law.primes ⌈q⌉₊) j n)
        (2*((j:ℝ)+1)*(4*(R z)^5/p)) := by
  obtain ⟨hpl,hp,hpu,hpf⟩ := left_band t w
  obtain ⟨hql,hq,hqu⟩ := right_band t w hb
  obtain ⟨hm,hn⟩ := full_bands t w hb hB
  have hp' : 0 < p := by linarith
  have hp'' : 0 < (⌊p⌋₊:ℝ) := by linarith
  have hq' : 1 ≤ q := by linarith
  obtain ⟨V,hV,hVm,hVd⟩ := fill (by linarith : 2 ≤ p) w.primes w.massP hm
  obtain ⟨hh,hl,hu,hlq⟩ := length_bounds hq' w.length
  have hm' := length_max t.large w.upper hu
  have hz : exp ((C+stretch)*(R z)^2) ≤ z := by
    simpa only [exp_log (zero_lt_one.trans t.base)] using exp_le_exp.mpr t.length
  refine ⟨V,⟨hpl,hpu,hql,hqu,hlq,hm',hV,hVm⟩,hh,hl,hm'.trans hz,hu,?_⟩
  intro j
  have h₀ : 0 < 1/(R z)^5 := one_div_pos.mpr (pow_pos (zero_lt_one.trans_le t.large) _)
  apply joint_stable (fun n he => (mem_band.mp (w.primes he)).2)
    (fun n he => (mem_band.mp he).2) (band_disjoint w.primes hq)
    (fun n he => (mem_primes.mp (hV he)).2) (fun n he => (mem_primes.mp he).2)
    (rounded_disjoint hp'.le hV hq) (h₀.trans_le w.massP) (h₀.trans_le hn)
  · exact drift_bound t.large hp' w.massP (hVd.trans
      ((div_le_div_iff₀ hp'' hp').mpr (by linarith)))
  · have he : 0 < (⌈q⌉₊:ℝ) := by linarith [Nat.le_ceil q]
    exact drift_bound t.large hp' hn ((upper hq').2.trans
      ((div_le_div_iff₀ he hp').mpr (by linarith [Nat.le_ceil q])))

end Rounding
end LastBlock

end
end AffineElliott
end
