module

public import AffineElliott.BlockCycle
public import AffineElliott.CharExpansion
public import AffineElliott.SquareTail

/-! # Values on prime powers suffice to identify the complete residue mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {Q q n m d : ℕ} {χ : DirichletCharacter ℂ q} {z : ℝ} {f g : ℕ → ℂ}

theorem MultiplicativeDisk.mul (hf : MultiplicativeDisk f) (hg : MultiplicativeDisk g) :
    MultiplicativeDisk (fun n => f n * g n) := by
  refine ⟨by simp [hf.1,hg.1],fun n hn => ?_,fun n m hn hm e => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 _ hn)).trans (hg.2.1 _ hn)
  dsimp only
  rw [hf.2.2 n m hn hm e,hg.2.2 n m hn hm e,mul_mul_mul_comm]

theorem MultiplicativeDisk.low (hf : MultiplicativeDisk f) (z : ℝ) :
    MultiplicativeDisk (lowPart z f) := by
  refine ⟨by simp [lowPart,smooth_one,hf.1],fun _ hn => hf.2.1 _ (parts_pos z hn).1,?_⟩
  intro n m hn hm h
  rw [lowPart,smooth_mul z hn hm]
  exact hf.2.2 _ _ (parts_pos z hn).1 (parts_pos z hm).1
    ((h.of_dvd_left (smooth_dvd hn _)).of_dvd_right (smooth_dvd hm _))

theorem MultiplicativeDisk.ratio (hf : MultiplicativeDisk f) (hg : Phase g) :
    MultiplicativeDisk (AffineElliott.ratio f g) := hf.mul hg.bar.1.disk

/-- Agreement with the given character on the units of a larger level
follows from agreement at every prime power outside it. -/
theorem MatchesAbove.unit [NeZero q] (hf : MatchesAbove χ f z)
    (hs : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → p ∣ Q)
    (hn : 0 < n) (hc : n.Coprime Q) : f n = χ n := by
  have hd : MultiplicativeDisk (fun d : ℕ => χ d) :=
    (show CompleteDisk (fun d : ℕ => χ d) from
      ⟨by simp,fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩).disk
  refine (mult_prime_product hf.1 hn).trans ((prod_congr rfl ?_).trans (mult_prime_product hd hn).symm)
  intro p hp
  obtain ⟨pr,hp,_⟩ := Nat.mem_primeFactors.mp hp
  have he := pr.coprime_iff_not_dvd.mp (hc.of_dvd_left hp)
  exact hf.2 p pr (lt_of_not_ge fun e => he (hs p pr e)) _

theorem MatchesAbove.stableAt [NeZero q] (hf : MatchesAbove χ f z) (hq : q ∣ Q)
    (hs : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → p ∣ Q) : StableAt Q f := by
  refine ⟨hf.1,fun J n hQ hn hc => ?_⟩
  let R := Q^(J+3)
  let m := n%R + R
  have hR : 0 < R := pow_pos hQ _
  have hm : 0 < m := Nat.add_pos_right _ hR
  have h : n ≡ m [MOD R] := by simp [m,Nat.ModEq]
  let d := n.gcd (Q^(J+2))
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hd' : d ∣ Q^(J+2) := Nat.gcd_dvd_right _ _
  have he : d*Q ∣ R := Nat.mul_dvd_mul hd' (dvd_refl Q)
  have hn' : d ∣ n := Nat.gcd_dvd_left _ _
  have hm' : d ∣ m := (h.dvd_iff ((dvd_mul_right d Q).trans he)).mp hn'
  have hg : n/d ≡ m/d [MOD Q] := by
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    rw [Nat.mul_div_cancel' hn',Nat.mul_div_cancel' hm']
    exact h.of_dvd he
  have h₁ := Nat.div_pos (Nat.le_of_dvd hn hn') hd
  have h₂ := Nat.div_pos (Nat.le_of_dvd hm hm') hd
  have h₃ : (n/d).Coprime Q := hc.coprime hQ hn
  have h₄ : (m/d).Coprime Q := hg.gcd_eq.symm.trans h₃
  have e := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hg.of_dvd hq)
  have ha := hf.1.2.2 _ _ hd h₁ ((h₃.pow_right (J+2)).of_dvd_right hd').symm
  have hb := hf.1.2.2 _ _ hd h₂ ((h₄.pow_right (J+2)).of_dvd_right hd').symm
  rw [Nat.mul_div_cancel' hn'] at ha
  rw [Nat.mul_div_cancel' hm'] at hb
  change f m = f n
  rw [ha,hb,hf.unit hs h₁ h₃,hf.unit hs h₂ h₄,e]

end
end AffineElliott
end
