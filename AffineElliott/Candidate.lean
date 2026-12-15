module

public import AffineElliott.SiteModel

/-! # Candidates and uniform bounds for the two divisor expansions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- A primitive character with its level and a real height. -/
structure Candidate where
  q : ℕ
  pos : 0 < q
  χ : DirichletCharacter ℂ q
  primitive : χ.IsPrimitive
  t : ℝ

instance Candidate.neZero (c : Candidate) : NeZero c.q := ⟨c.pos.ne'⟩

def Candidate.H (c : Candidate) := fullTwist c.χ c.t

theorem Candidate.phase (c : Candidate) : Phase c.H := fullTwist_phase c.χ c.t

def Candidate.fits (c : Candidate) (s : PhaseSite) (X A ε : ℝ) :=
  (c.q:ℝ) ≤ (log X)^A ∧ |c.t| ≤ X^A ∧
  distSq s.f (twist c.χ c.t) s.cutoff ≤ ε * log (log X)

variable {s : PhaseSite} {c : Candidate} {X A ε κ x z V : ℝ}

theorem hasFit_iff : HasFit s.f X s.cutoff A ε ↔ ∃ c : Candidate, c.fits s X A ε := by
  constructor
  · rintro ⟨q,hq,h,χ,hχ,t,ht,hd⟩
    exact ⟨⟨q,hq,χ,hχ,t⟩,h,ht,hd⟩
  · rintro ⟨c,h,ht,hd⟩
    exact ⟨c.q,c.pos,h,c.χ,c.primitive,c.t,ht,hd⟩

theorem Candidate.fits.masses (hc : c.fits s X A (κ^2)) (hκ : 0 < κ)
    (hM : ∑ p ∈ primes s.cutoff, 1/(p:ℝ) ≤ 2 * log (log X))
    (hv : exp (6*κ*log (log X)) ≤ V) (hzy : z ≤ s.cutoff) :
    MassBound (lowPart z (ratio s.f c.H)) V ∧
    MassBound (middlePart z s.cutoff (ratio s.f c.H)) V := by
  have hf := ratio_phase s.phase c.phase
  constructor
  · refine fit_mass s.phase (low_phase _ hf) hκ ?_ ?_ hM hc.2.2 hv
    · intro p hp
      rw [low_prime hf _ hp]
      split <;> simp [Candidate.H]
    · intro p hp h
      rw [low_prime hf _ hp,ite_eq_right (not_le.mpr (lt_of_le_of_lt hzy h))]
  · refine fit_mass s.phase (middle_phase _ _ hf) hκ ?_ ?_ hM hc.2.2 hv
    · intro p hp
      rw [middle_prime hf _ _ hp]
      split <;> simp [Candidate.H]
    · intro p hp h
      rw [middle_prime hf _ _ hp,ite_eq_right (fun k => not_le.mpr h k.2)]

/-- Conditions on the scales in the near case. -/
structure DriftRange (s : PhaseSite) (X z κ V : ℝ) : Prop where
  pos : 0 < X
  large : 2 ≤ V
  cutoff : 1 ≤ s.cutoff
  cutoff_log : V^120 ≤ log s.cutoff
  size : V^120 ≤ log X
  small : 1 ≤ z
  nested : z ≤ s.cutoff
  power : log z ≤ V^40
  kpos : 0 < κ
  mertens : ∑ p ∈ primes s.cutoff, 1/(p:ℝ) ≤ 2 * log (log X)
  growth : exp (6*κ*log (log X)) ≤ V

theorem Candidate.fits.drift (hc : c.fits s X A (κ^2)) (hr : DriftRange s X z κ V)
    {t : ℝ} (hx : 0 < x) (he : |log x-log X| ≤ V^60/2)
    (ht : (3+|t| * log x)*log s.cutoff ≤ exp (V^60)) :
    ‖tmean t x (s.centered X z c.H)‖ ≤ 86000/V^19 := by
  obtain ⟨ha,hb⟩ := hc.masses hr.kpos hr.mertens hr.growth hr.nested
  have hf := ratio_phase s.phase c.phase
  refine residual_drift hr.large hr.pos hr.size hr.small hr.power hr.cutoff hr.cutoff_log
    hx he ht (low_phase z hf) ha ?_ (middle_phase _ _ hf) hb (s.ratio_bound c.phase)
    (s.middle_bound _ c.phase) (s.middle_convolution _ c.phase)
    (s.low_convolution _ c.phase hr.nested)
  intro p hp h
  rw [low_prime hf z hp,ite_eq_right (not_le.mpr h)]

theorem Candidate.fits.mask (hc : c.fits s X A (κ^2)) (hr : DriftRange s X z κ V)
    {b : ℕ} [NeZero b] (hb : (b:ℝ) ≤ z) (hb' : 1+log b ≤ V)
    {t : ℝ} (hx : 0 < x) (he : |log x-log X| ≤ V^60/4)
    (ht : (3+|t| * log x)*log s.cutoff ≤ exp (V^60)) :
    ‖tmean t x (unitsOnly b (s.centered X z c.H))‖ ≤ 86000/V^18 := by
  refine mask_drift (NeZero.pos b) hr.large hb' hx he hr.cutoff ht
    (ratio_phase s.phase c.phase) ?_ (fun _ => hc.drift hr)
  intro d hd hd' n hn
  exact s.centered_mul _ c.phase hr.nested hd'
    ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos b) hd)).trans hb) hn

end
end AffineElliott
end
