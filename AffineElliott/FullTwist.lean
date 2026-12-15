module

public import AffineElliott.PhaseFactor

/-! # Filling in the conductor primes of a Dirichlet twist -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open DirichletCharacter
variable {n p q b : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}

/-- Assign one to all primes dividing the level. -/
def extendedChar (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  fromPrimes fun p : ℕ => if p ∣ q then 1 else χ p

def fullTwist (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) : ℂ :=
  extendedChar χ n * arch s n

theorem extendedChar_prime (χ : DirichletCharacter ℂ q) (hp : p.Prime) :
    extendedChar χ p = if p ∣ q then 1 else χ p := fromPrimes_prime _ hp

theorem char_unit [NeZero q] (χ : DirichletCharacter ℂ q) (hn : n.Coprime q) :
    ‖χ n‖ = 1 := χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hn).unit

theorem extendedChar_phase [NeZero q] (χ : DirichletCharacter ℂ q) :
    Phase (extendedChar χ) := by
  refine fromPrimes_phase (fun p hp => ?_)
  split
  · exact norm_one
  · rename_i h
    exact char_unit χ (hp.coprime_iff_not_dvd.mpr h)

theorem fullTwist_phase [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℝ) :
    Phase (fullTwist χ s) := (extendedChar_phase χ).mul (arch_phase s)

theorem extendedChar_unit [NeZero q] (χ : DirichletCharacter ℂ q) (hn : 0 < n)
    (hc : n.Coprime q) : extendedChar χ n = χ n := by
  have hh : CompleteDisk (fun d : ℕ => χ d) := by
    exact ⟨by simp,fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩
  refine (extendedChar_phase χ).1.agree hh hn (fun p hp => ?_)
  obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (extendedChar_prime χ pr).trans (ite_eq_right
    (pr.coprime_iff_not_dvd.mp (hc.of_dvd_left dvd)))

theorem fullTwist_unit [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (hn : 0 < n) (hc : n.Coprime q) : fullTwist χ t n = twist χ t n := by
  rw [fullTwist,extendedChar_unit χ hn hc,twist,arch_eq hn]

theorem fullTwist_pair [NeZero q] [NeZero b] (hχ : χ.IsPrimitive)
    (ha : Aligned χ (ψ.ringHomComp (starRingEnd ℂ))) (s t : ℝ) (hn : 0 < n) :
    fullTwist χ t n * twist ψ s n = if n.Coprime b then arch (t+s) n else 0 := by
  obtain ⟨hd,he⟩ := ha.descend hχ
  by_cases h : n.Coprime b
  · have e : χ n = conj (ψ n) := (changed_value χ hd h).symm.trans (by rw [he]; rfl)
    rw [ite_eq_left h,fullTwist,extendedChar_unit χ hn (h.of_dvd_right hd),e,twist,
      ← arch_eq hn,arch_add,mul_mul_mul_comm,Complex.conj_mul',char_unit ψ h]
    simp
  · have hz := ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime n b).mp h)
    simp [twist,hz,h]

end
end AffineElliott
end
