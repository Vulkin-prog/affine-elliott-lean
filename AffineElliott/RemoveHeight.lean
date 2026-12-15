module

public import AffineElliott.FreeNoise

/-! # Exact removal and restoration of a trial archimedean height -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


def GeneralSite.demod (s : GeneralSite) (t : ℝ) : GeneralSite :=
  ⟨s.cutoff,ratio s.f (arch t),ratio s.B (arch t),s.mult.ratio (arch_phase t),
    fun n hn => by rw [ratio,norm_mul,RCLike.norm_conj,(arch_phase t).2 _ hn,mul_one]
                   exact s.bounded _ hn⟩

theorem GeneralSite.demod_value (s : GeneralSite) (t : ℝ) (n : ℕ) :
    (s.demod t).value n * arch t n = s.value n := by
  by_cases hn : n = 0
  · simp [hn,GeneralSite.value,marked,positivePart]
  have hp := Nat.pos_of_ne_zero hn
  have hv := parts_pos s.cutoff hp
  have he : arch t (smooth s.cutoff n) * arch t (rough s.cutoff n) = arch t n := by
    rw [← (arch_phase t).1.2.2 _ _ hv.1 hv.2,parts_mul _ hp]
  simp only [GeneralSite.value,marked,positivePart,demod,ite_eq_right hn,ratio]
  calc
    _ = (s.f (smooth s.cutoff n)*s.B (rough s.cutoff n)) *
        (arch t n * conj (arch t (smooth s.cutoff n)*arch t (rough s.cutoff n))) := by
      rw [map_mul];ring
    _ = _ := by rw [he,(arch_phase t).cancel hp,mul_one]

theorem GeneralSite.demod_distance (s : GeneralSite) (t : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (u : ℝ) :
    distSq (s.demod t).f (twist χ u) s.cutoff = distSq s.f (twist χ (t+u)) s.cutoff := by
  refine sum_congr rfl fun p hp => ?_
  have hn := (mem_filter.mp hp).2.pos
  simp only [demod,ratio,twist,← arch_eq hn,arch_add,map_mul]
  ring_nf

theorem ratio_flat (f : ℕ → ℂ) (c : Candidate) :
    ratio (ratio f (arch c.t)) c.flat.H = ratio f c.H := by
  funext n
  rw [Candidate.flat_H]
  simp only [ratio,Candidate.H,fullTwist,map_mul]
  ring

theorem GeneralSite.demod_approx (s : GeneralSite) (c : Candidate) (X z : ℝ) (n : ℕ) :
    (s.demod c.t).approx X z c.flat.H n * arch c.t n = s.approx X z c.H n := by
  have he : (s.demod c.t).middle z c.flat.H = s.middle z c.H := by
    funext x
    simp only [middle,demod,ratio_flat]
  by_cases hn : n = 0
  · simp [hn,approx,positivePart]
  simp only [approx,amplitude,he,positivePart,ite_eq_right hn,GeneralSite.model]
  have hr : ratio (s.demod c.t).f c.flat.H = ratio s.f c.H := ratio_flat _ c
  rw [hr,Candidate.flat_H]
  change _ = _ * (extendedChar c.χ n * arch c.t n * _)
  ring

theorem GeneralSite.demod_error (s : GeneralSite) (c : Candidate) (X : ℝ) (n : ℕ) :
    SlowTest.modulated (s.demod c.t) X (some c.flat) c.t n =
      (s.value n - s.approx X (slowSplit s.cutoff) c.H n)/2 := by
  rw [SlowTest.modulated,testOne,div_mul_eq_mul_div,sub_mul,demod_value,demod_approx]
  rfl

/-- The conductor and squared distance at the actual cutoff. -/
def FixedFit (s : GeneralSite) (c : Candidate) (K : ℝ) :=
  (c.q:ℝ) ≤ K ∧ distSq s.f (twist c.χ c.t) s.cutoff ≤ K

theorem FixedFit.demod {s : GeneralSite} {c : Candidate} {K : ℝ} (h : FixedFit s c K) :
    BoundedFit (s.demod c.t).f s.cutoff c.flat K := by
  refine ⟨h.1,?_,?_⟩
  · change |(0:ℝ)| ≤ K
    rw [abs_zero]
    exact (Nat.cast_nonneg _).trans h.1
  change distSq (s.demod c.t).f (twist c.χ 0) s.cutoff ≤ K
  rw [GeneralSite.demod_distance,add_zero]
  exact h.2

theorem FixedFit.close {s : GeneralSite} {c : Candidate} {K : ℝ} (h : FixedFit s c K) :
    Close s.f s.cutoff K c.t := ⟨c.q,c.pos,h.1,c.χ,c.primitive,h.2⟩

theorem Close.candidate {s : GeneralSite} {t K : ℝ} (h : Close s.f s.cutoff K t) :
    ∃ c : Candidate, c.t = t ∧ FixedFit s c K := by
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := h
  exact ⟨⟨q,hq,χ,hχ,t⟩,rfl,hq',hd⟩

end
end AffineElliott
end
