module

public import AffineElliott.PrimeLoss
public import AffineElliott.SiteModel
public import AffineElliott.Candidate

/-! # The finite-prime model at an arbitrary common level -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k Q B p n : ℕ} {c : Fin k → Candidate} {z : ℝ}

def Candidate.errorPhase (c : Candidate) (s : PhaseSite) := ratio s.f c.H

/-- The arithmetic part of a model after removing the real oscillation. -/
def Candidate.finitePart (c : Candidate) (s : PhaseSite) (z : ℝ) (n : ℕ) :=
  extendedChar c.χ n * lowPart z (c.errorPhase s) n

theorem Candidate.error_phase (c : Candidate) (s : PhaseSite) : Phase (c.errorPhase s) :=
  ratio_phase s.phase c.phase

theorem Candidate.finite_phase (c : Candidate) (s : PhaseSite) (z : ℝ) :
    Phase (c.finitePart s z) := (extendedChar_phase _).mul (low_phase _ (c.error_phase s))

theorem Candidate.assemble (c : Candidate) (s : PhaseSite) (z : ℝ) (n : ℕ) :
    s.model z c.H n = c.finitePart s z n * arch c.t n := by
  unfold PhaseSite.model Candidate.finitePart Candidate.errorPhase
  rw [show c.H n = extendedChar c.χ n * arch c.t n from rfl]
  ring

def blockLevel (B : ℕ) (c : Fin k → Candidate) := B * ∏ j, (c j).q

theorem blockLevel_pos (hB : 0 < B) (c : Fin k → Candidate) :
    0 < blockLevel B c := Nat.mul_pos hB (prod_pos fun i _ => (c i).pos)

theorem candidate_dvd (B : ℕ) (c : Fin k → Candidate) (j : Fin k) :
    (c j).q ∣ blockLevel B c :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => (c i).q) (mem_univ j)) _

def otherPrimes (z : ℝ) (Q : ℕ) := (primes z).filter fun p => ¬p ∣ Q

def modelLevel (Q : ℕ) (z : ℝ) := modulus Q (otherPrimes z Q)

theorem other_mem (hz : 0 ≤ z) :
    p ∈ otherPrimes z Q ↔ p.Prime ∧ (p:ℝ) ≤ z ∧ ¬p ∣ Q := by
  rw [otherPrimes,mem_filter,primes_mem hz,and_assoc]

theorem other_prime (h : p ∈ otherPrimes z Q) : p.Prime :=
  (mem_filter.mp (mem_filter.mp h).1).2

theorem modelLevel_pos (hQ : 0 < Q) (z : ℝ) : 0 < modelLevel Q z :=
  modulus_pos hQ (fun _ h => other_prime h)

def Candidate.basePart (c : Candidate) (s : PhaseSite) (z : ℝ) (Q : ℕ) :=
  fromPrimes fun p => if p ∣ Q then c.finitePart s z p else c.χ p

theorem Candidate.base_away (c : Candidate) (s : PhaseSite) (z : ℝ) (Q : ℕ) :
    CharacterAway Q c.χ (c.basePart s z Q) := by
  intro p hp h
  rw [Candidate.basePart,fromPrimes_prime _ hp,ite_eq_right h]

theorem Candidate.base_based (c : Candidate) (s : PhaseSite) (z : ℝ) (hd : c.q ∣ Q) :
    BasedOn Q (c.basePart s z Q) := by
  refine ⟨fromPrimes_phase ?_,c.q,c.pos,hd,c.χ,c.base_away _ _ _⟩
  intro p hp
  split
  · exact (c.finite_phase _ _).2 _ hp.pos
  · rename_i h
    exact char_unit c.χ (hp.coprime_iff_not_dvd.mpr (fun he => h (he.trans hd)))

theorem Candidate.finite_split (c : Candidate) (s : PhaseSite) (hz : 0 ≤ z) (hd : c.q ∣ Q)
    (hn : 0 < n) :
    c.finitePart s z n =
      c.basePart s z Q n * packet (otherPrimes z Q) (c.errorPhase s) n := by
  have hg := c.error_phase s
  have hh := extend_packet (c.base_based s z hd)
    (fun p (hp : p ∈ otherPrimes z Q) => hg.2 _ (other_prime hp).pos)
  refine (c.finite_phase s z).1.agree hh.1.1 hn ?_
  intro p hp
  have pr := (Nat.mem_primeFactors.mp hp).1
  simp only [Candidate.basePart,fromPrimes_prime _ pr,packet_prime _ _ pr,other_mem hz,pr,true_and]
  by_cases h : p ∣ Q
  · simp [h]
  have hq : ¬p ∣ c.q := fun e => h (e.trans hd)
  simp [Candidate.finitePart,extendedChar_prime _ pr,low_prime hg z pr,hq,h]

theorem Candidate.finite_based (c : Candidate) (s : PhaseSite) (z : ℝ) (hd : c.q ∣ Q) :
    BasedOn (modelLevel Q z) (c.finitePart s z) := by
  refine ⟨c.finite_phase _ _,c.q,c.pos,dvd_mul_of_dvd_left hd _,c.χ,?_⟩
  intro p hp h
  have hq : ¬p ∣ Q := fun e => h (dvd_mul_of_dvd_left e _)
  have h' : ¬p ∣ c.q := fun e => hq (e.trans hd)
  have he : z < p := lt_of_not_ge fun e => h (dvd_mul_of_dvd_right
    (dvd_prod_of_mem id ((other_mem ((Nat.cast_nonneg p).trans e)).mpr ⟨hp,e,hq⟩)) _)
  simp [Candidate.finitePart,extendedChar_prime _ hp,low_prime (c.error_phase s) z hp,
    h',not_le.mpr he]

end
end AffineElliott
end
