module

public import AffineElliott.MarkContraction

/-! # Stability of the two normalized marks under a change of prime sets -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
namespace Rounding
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (primes mem_primes)
variable {P U P' U' : Finset ℕ} {j m k a b N : ℕ} {f g : ℕ → ℝ} {A B : ℝ}

def drift (P Q : Finset ℕ) := mass (P \ Q) + mass (Q \ P)

theorem drift_nn (P Q : Finset ℕ) : 0 ≤ drift P Q := add_nonneg (mass_nn _) (mass_nn _)

theorem mass_change (P Q : Finset ℕ) : |mass Q - mass P| ≤ drift P Q := by
  have h (S T : Finset ℕ) : mass (S ∩ T) + mass (S \ T) = mass S :=
    sum_inter_add_sum_sdiff S T _
  have h₁ := h P Q
  have h₂ := h Q P
  rw [inter_comm] at h₂
  unfold drift
  exact abs_le.mpr ⟨by linarith [mass_nn (Q \ P)],by linarith [mass_nn (P \ Q)]⟩

theorem raw_change (P Q : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) :
    Unscaled P f n - Unscaled Q f n = Unscaled (P \ Q) f n - Unscaled (Q \ P) f n := by
  have h (S T : Finset ℕ) : Unscaled (S ∩ T) f n + Unscaled (S \ T) f n =
      Unscaled S f n := sum_inter_add_sum_sdiff S T _
  have h₁ := h P Q
  have h₂ := h Q P
  rw [inter_comm] at h₂
  linarith

theorem Mean.change (hf : Mean f 1) (hp : PrimeSet P) (hp' : PrimeSet P')
    (hm : 0 < mass P) (he : drift P P' ≤ A * mass P) :
    Mean (fun n => Divide P f n - Divide P' f n) (2*A) := by
  have h₁ := hf.raw (show PrimeSet (P \ P') from fun p h => hp p (mem_sdiff.mp h).1)
  have h₂ := hf.raw (show PrimeSet (P' \ P) from fun p h => hp' p (mem_sdiff.mp h).1)
  have h₃ := (hf.divide hp').scale (mass P' - mass P)
  have hw := (((h₁.sub h₂).add h₃).scale (mass P)⁻¹)
  have hi (n : ℕ) : (mass P)⁻¹ *
      (Unscaled (P \ P') f n - Unscaled (P' \ P) f n + (mass P' - mass P)*Divide P' f n) =
        Divide P f n - Divide P' f n := by
    rw [←raw_change,←Divide.cancel hp,←Divide.cancel hp']
    field_simp
    ring
  simp only [hi,mul_one,abs_of_pos (inv_pos.mpr hm)] at hw
  refine hw.mono ?_
  rw [inv_mul_le_iff₀ hm]
  change drift P P' + |mass P' - mass P| ≤ _
  linarith [mass_change P P']

theorem mark_divide (U : Finset ℕ) : mark U = Divide U (fun _ => 1) := rfl

def joint (P U : Finset ℕ) (j n : ℕ) := ν P j n * mark U n

theorem joint_zero (P U : Finset ℕ) : joint P U 0 = mark U := by
  funext n
  simp [joint]

theorem joint_succ (hp : PrimeSet P) (hu : PrimeSet U) (hd : Disjoint P U) (j : ℕ) :
    joint P U (j+1) = Divide P (joint P U j) := by
  funext n
  rw [joint,nu_succ hp,Divide,Unscaled,sum_mul,mul_sum]
  refine sum_congr rfl fun p h => ?_
  split
  next hdiv =>
    have hm : mark U n = mark U (n/p) := by
      simpa only [Nat.mul_div_cancel' hdiv] using mark_mul hp hu hd h (n/p)
    rw [hm,joint,mul_assoc]
  simp

theorem joint_one (hp : PrimeSet P) (hu : PrimeSet U) (hd : Disjoint P U) (j : ℕ) :
    Mean (joint P U j) 1 := by
  induction j with
  | zero => rw [joint_zero,mark_divide];exact mean_const.divide hu
  | succ j ih => rw [joint_succ hp hu hd];exact ih.divide hp

theorem joint_stable (hp : PrimeSet P) (hu : PrimeSet U) (hd : Disjoint P U)
    (hp' : PrimeSet P') (hu' : PrimeSet U') (hd' : Disjoint P' U')
    (hm : 0 < mass P) (hn : 0 < mass U')
    (h₁ : drift P P' ≤ A * mass P) (h₂ : drift U' U ≤ A * mass U') (j : ℕ) :
    Mean (fun n => joint P U j n - joint P' U' j n) (2*((j:ℝ)+1)*A) := by
  induction j with
  | zero =>
    have h := (mean_const.change hu' hu hn h₂).neg
    simpa only [joint_zero,mark_divide,Nat.cast_zero,zero_add,mul_one,neg_sub] using h
  | succ j ih =>
    rw [joint_succ hp hu hd,joint_succ hp' hu' hd']
    have h₃ := (joint_one hp' hu' hd' j).change hp hp' hm h₁
    have h := (ih.divide hp).add h₃
    simp only [Divide.sub,sub_add_sub_cancel] at h
    exact h.mono (by push_cast; exact le_of_eq (by ring))

end Rounding
end LastBlock

end
end AffineElliott
end
