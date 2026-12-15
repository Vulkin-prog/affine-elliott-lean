module

public import AffineElliott.GeneralModel
public import AffineElliott.StablePowers
public import AffineElliott.FiniteModel
public import AffineElliott.ResidueApprox

/-! # The arithmetic factor for general inputs and its convergent residue approximations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M Q n p : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {z : ℝ}

theorem smooth_power (z : ℝ) (hn : 0 < n) (l : ℕ) :
    smooth z (n^l) = smooth z n ^ l := by
  induction l with
  | zero => simp [smooth_one]
  | succ l ih => rw [pow_succ,pow_succ,smooth_mul z (pow_pos hn l) hn,ih]

theorem modelLevel_covers (Q : ℕ) (hp : p.Prime) (hz : (p:ℝ) ≤ z) : p ∣ modelLevel Q z := by
  by_cases he : p ∣ Q
  · exact dvd_mul_of_dvd_left he _
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem id
    ((other_mem ((Nat.cast_nonneg _).trans hz)).mpr ⟨hp,hz,he⟩)) _

/-- The factor P from (scalar), with the full small-prime part. -/
def GeneralSite.finitePart (s : GeneralSite) (c : Candidate) (z : ℝ) (n : ℕ) :=
  extendedChar c.χ n * lowPart z (ratio s.f c.H) n

theorem GeneralSite.finite_disk (s : GeneralSite) (c : Candidate) (z : ℝ) :
    MultiplicativeDisk (s.finitePart c z) :=
  (extendedChar_phase c.χ).1.disk.mul ((s.mult.ratio c.phase).low z)

theorem GeneralSite.finite_match (s : GeneralSite) (c : Candidate) (hz : (c.q:ℝ) ≤ z) :
    MatchesAbove c.χ (s.finitePart c z) z := by
  refine ⟨s.finite_disk _ _,fun p hp he l => ?_⟩
  have hq : ¬p ∣ c.q := fun e => not_le.mpr he ((Nat.cast_le.mpr (Nat.le_of_dvd c.pos e)).trans hz)
  rw [finitePart,(extendedChar_phase c.χ).1.pow hp.pos,extendedChar_prime _ hp,ite_eq_right hq,
    lowPart,smooth_power z hp.pos,smooth_prime _ hp,ite_eq_right (not_le.mpr he),one_pow,
    (s.mult.ratio c.phase).1,mul_one,Nat.cast_pow,map_pow]

theorem GeneralSite.assemble (s : GeneralSite) (c : Candidate) (z : ℝ) (n : ℕ) :
    s.model z c.H n = s.finitePart c z n * arch c.t n := by
  unfold GeneralSite.model GeneralSite.finitePart
  rw [show c.H n = extendedChar c.χ n * arch c.t n from rfl]
  ring

def generalArithmetic (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) (z : ℝ) :=
  finiteMean a b M (modelLevel (blockLevel M c) z) w (fun j => (s j).finitePart (c j) z)

variable {s : Fin k → GeneralSite} {c : Fin k → Candidate}

theorem general_stable (hq : ∀ i, ((c i).q:ℝ) ≤ z) (M : ℕ) (s : Fin k → GeneralSite)
    (j : Fin k) : StableAt (modelLevel (blockLevel M c) z) ((s j).finitePart (c j) z) :=
  ((s j).finite_match (c j) (hq j)).stableAt (dvd_mul_of_dvd_left (candidate_dvd M c j) _)
    (fun _ hp h => modelLevel_covers _ hp h)

theorem general_arithmetic_limit (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → GeneralSite) (hq : ∀ i, ((c i).q:ℝ) ≤ z) :
    Tendsto (fun J => blockAverage a b M (modelLevel (blockLevel M c) z) J w
      (fun j => (s j).finitePart (c j) z)) atTop (𝓝 (generalArithmetic a b M s c w z)) :=
  stable_finiteMean_limit ha hM (modelLevel_pos (blockLevel_pos hM c) z) hw (general_stable hq M s)

theorem general_arithmetic_bound (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → GeneralSite) (hq : ∀ i, ((c i).q:ℝ) ≤ z) :
    ‖generalArithmetic a b M s c w z‖ ≤ 1 :=
  stable_finiteMean_bound ha hM (modelLevel_pos (blockLevel_pos hM c) z) hw (general_stable hq M s)

theorem general_arithmetic_residue (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (s : Fin k → GeneralSite) (hq : ∀ i, ((c i).q:ℝ) ≤ z) :
    ResidueMean a b w (fun j => (s j).finitePart (c j) z) (generalArithmetic a b M s c w z) :=
  stable_finiteMean_residue ha hM (modelLevel_pos (blockLevel_pos hM c) z) hw (general_stable hq M s)

end
end AffineElliott
end
