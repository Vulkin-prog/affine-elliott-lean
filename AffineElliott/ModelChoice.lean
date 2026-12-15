module

public import AffineElliott.LocalElliott
public import AffineElliott.GeneralReplacement

/-! # Conjugating a general multiplicative site and its primitive candidate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {Y D ε z : ℝ} {s : GeneralSite} {c : Candidate}

def Candidate.bar (c : Candidate) : Candidate :=
  ⟨c.q,c.pos,c.χ⁻¹,c.primitive.inv,-c.t⟩

def Candidate.choose (c : Candidate) (e : Bool) := if e then c.bar else c

theorem Candidate.bar_H (c : Candidate) (n : ℕ) : c.bar.H n = conj (c.H n) := by
  change fullTwist c.χ⁻¹ (-c.t) n = conj (fullTwist c.χ c.t n)
  simp only [fullTwist, extendedChar, fromPrimes, Finsupp.prod, arch_neg, map_mul, map_prod,
    map_pow, char_inverse, apply_ite (⇑(starRingEnd ℂ)), map_one]

theorem Candidate.choose_H (c : Candidate) (e : Bool) (n : ℕ) :
    (c.choose e).H n = conjChoice e (c.H n) := by
  cases e
  · rfl
  · exact bar_H _ _

def GeneralSite.choose (s : GeneralSite) (e : Bool) : GeneralSite :=
  ⟨s.cutoff, fun n => conjChoice e (s.f n), fun n => conjChoice e (s.B n),
    disk_choice s.mult e, fun n hn => (conjChoice_norm e _).trans_le (s.bounded n hn)⟩

theorem Candidate.matchesSite.choose (h : c.matchesSite s Y D ε) (e : Bool) :
    (c.choose e).matchesSite (s.choose e) Y D ε := by
  cases e with
  | false => exact h
  | true =>
    refine ⟨⟨h.1.1,?_⟩,?_⟩
    · change |-c.t| ≤ Y^D
      rw [abs_neg]
      exact h.1.2
    · exact (distance_inverse c.χ c.t s.cutoff s.f).trans_le h.2

theorem GeneralSite.choose_value (s : GeneralSite) (e : Bool) (n : ℕ) :
    (s.choose e).value n = conjChoice e (s.value n) := by
  by_cases hn : n = 0 <;> simp [choose,value,marked,positivePart,hn]

theorem conjChoice_map_real (e : Bool) (x : ℝ) : conjChoice e (x:ℂ) = x := by
  cases e <;> simp

theorem conjChoice_conj (e : Bool) (z : ℂ) : conjChoice e (conj z) = conj (conjChoice e z) := by
  cases e <;> rfl

theorem GeneralSite.choose_approx (c : Candidate) (e : Bool) (Y : ℝ)
    (hz : z ≤ s.cutoff) {n : ℕ} (hn : 0 < n) :
    (s.choose e).approx Y z (c.choose e).H n = conjChoice e (s.approx Y z c.H n) := by
  rw [(s.choose e).approx_splice Y hz (c.choose e).phase hn, s.approx_splice Y hz c.phase hn,
    map_div₀, conjChoice_map_real, map_sum]
  simp only [spliced, spliceTwist, choose_value, Candidate.choose_H, map_mul, conjChoice_conj]

theorem GeneralSite.approx_disk (c : Candidate) (hY : 0 < Y) (hz : z ≤ s.cutoff)
    (n : ℕ) : ‖s.approx Y z c.H n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with h | h
  · simp [approx,positivePart,h]
  · exact s.approx_bound hY hz c.phase h

end
end AffineElliott
end
