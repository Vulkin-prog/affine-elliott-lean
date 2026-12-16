module

public import AffineElliott.RemovingMark

/-! # Iterating exact division through all the small primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal
open Chowla.Levels (Word)
open Chowla.Direct (Geometry)
variable {x : ℝ} {u p h v r l n : ℕ}

open Chowla.Levels.Band (F mark ν mass mark_mul F_succ)
open Chowla.MarkedGraph (score Supported)
variable {S U : Finset ℕ} {f : Word} {j : ℕ}

variable {D : Scene} {s m : ℕ} {q ε : ℝ}

variable {P Q : ℕ}

theorem div_window (hp : 0 < p) (hph : p ≤ h) :
    h ≤ dividedLength h p * p ∧ dividedLength h p * p ≤ 3*h := by
  have hlo := Nat.mod_lt h hp
  have hhi := Nat.div_add_mod h p
  rw [mul_comm] at hhi
  unfold dividedLength
  rw [add_mul]
  omega

/-- Removing all j marks does not increase the nilsequence budget. The depth
and distortion bounds here are independent of the number of available primes. -/
theorem no_marks (σ : Signal) (hs : ∀ p ∈ S, Nat.Prime p)
    (hS : ∀ p ∈ S, p ≤ 2*P) (hne : S.Nonempty)
    (hd : Disjoint S (Chowla.Law.primes Q)) (ha : @Chowla.Acts σ S)
    (hx : ((2*P : ℕ):ℝ)^j ≤ x) (hh : (2*P)^j ≤ h) (he : 0 ≤ ε)
    (hm : ∀ d : ℕ, 0 < d → d ≤ (2*P)^j →
      ∀ H : ℕ, h ≤ H*d → H*d ≤ 3^j*h →
      maximal ⟨σ,x/d,P,Q,H,S,0⟩ s m q ≤ ε) :
    maximal ⟨σ,x,P,Q,h,S,j⟩ s m q ≤ 6^j*ε := by
  induction j generalizing x h with
  | zero =>
    simpa using hm 1 (by decide) (by simp) h (by simp) (by simp)
  | succ j ih =>
    have pos : 0 < 2*P := by
      obtain ⟨p,hp⟩ := hne
      exact (hs p hp).pos.trans_le (hS p hp)
    have low : 2*P ≤ (2*P)^(j+1) := Nat.le_self_pow (by omega) _
    have x0 : ((2*P : ℕ):ℝ) ≤ x := le_trans (by exact_mod_cast low) hx
    have h0 := low.trans hh
    rw [pow_succ',mul_assoc]
    refine peel_mean (D:=⟨σ,x,P,Q,h,S,j⟩) (ε:=6^j*ε) hs hne hd ha
      (fun p hp => le_trans (by exact_mod_cast hS p hp) x0)
      (fun p hp => (hS p hp).trans h0) (by positivity) ?_
    intro p hp
    have hp' := (hs p hp).pos
    have hsp := hS p hp
    have hh' : (2*P)^j*p ≤ h :=
      le_trans (Nat.mul_le_mul_left _ hsp) (by rwa [← pow_succ])
    have hx' : ((2*P : ℕ):ℝ)^j ≤ x/p := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < p)).mpr
      rw [pow_succ] at hx
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsp) (by positivity)) hx
    refine ih (x:=x/p) (h:=dividedLength h p) hx'
      (le_trans ((Nat.le_div_iff_mul_le hp').mpr hh') (Nat.le_add_right _ _)) ?_
    intro d hd' hd'' H hlow hhigh
    obtain ⟨hl,hu⟩ := div_window hp' (hsp.trans h0)
    rw [←div_mul_eq_div_div,←Nat.cast_mul]
    have hfinal := hm (p*d) (by positivity)
      (by rw [pow_succ']; exact Nat.mul_le_mul hsp hd'') H
    refine hfinal (hl.trans ?_) ?_
    · rw [mul_comm p, ←mul_assoc]
      exact Nat.mul_le_mul_right _ hlow
    · rw [mul_comm p, ←mul_assoc, pow_succ, mul_assoc (3^j)]
      apply le_trans (Nat.mul_le_mul_right p hhigh)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hu

end LastBlock

end
end AffineElliott
end
