module

public import AffineElliott.FreeMultiplier

/-! # Exact transport of integer cube sums along a positive stride -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
namespace Stretch
variable {a l m t d M : ℕ} {b : ℤ} {f w : ℕ → ℂ}

def stride (a : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (a:ℤ)

theorem reflection (ha : 0 < a) (Q : Set ℤ) : ReflectsPairSums (stride a) Q := by
  intro x _ y _ z _ u _ h
  rw [← map_add,← map_add] at h
  exact mul_left_cancel₀ (by positivity : (a:ℤ) ≠ 0) h

theorem support_change (d : ℕ) (Q R : Finset ℤ) (f g : ℤ → ℂ)
    (he : restrictTo Q f = restrictTo R g) :
    supportedCubeSum d (Q : Set ℤ) (fun _ => f) =
      supportedCubeSum d (R : Set ℤ) (fun _ => g) := by
  rw [supportedCubeSum_eq_tsum,supportedCubeSum_eq_tsum,he]

theorem stretch_sum (ha : 0 < a) (ht : t ≤ m) {f g : ℤ → ℂ}
    (hf : ∀ x ∈ Ico (0:ℤ) m, t ≤ x → f x = 0)
    (he : ∀ x ∈ Ico (0:ℤ) t, g (a*x) = f x)
    (hg : ∀ y ∈ Ico (0:ℤ) (a*t:ℕ), ¬ (a:ℤ) ∣ y → g y = 0) (d : ℕ) :
    supportedCubeSum d (Ico (0:ℤ) m : Set ℤ) (fun _ => f) =
      supportedCubeSum d (Ico (0:ℤ) (a*t:ℕ) : Set ℤ) (fun _ => g) := by
  let Q := Ico (0:ℤ) t
  let φ := stride a
  have hp : (0:ℤ) < a := by exact_mod_cast ha
  have hi := reflection ha (Q : Set ℤ)
  calc
    _ = supportedCubeSum d (Q : Set ℤ) (fun _ => f) := by
      apply support_change
      funext x
      simp only [restrictTo,Q,mem_Ico]
      split_ifs with h h' h'
      · rfl
      · exact hf _ (mem_Ico.mpr h) (by omega)
      · omega
      rfl
    _ = supportedCubeSum d (↑(Q.image φ) : Set ℤ)
        (fun _ => imageExtension φ Q f) := by
      simp only [Finset.coe_image]
      exact (supportedCubeSum_imageExtension hi d (fun _ => f)).symm
    _ = _ := by
      apply support_change
      funext y
      rw [restrictTo,restrictTo]
      by_cases hy : y ∈ Q.image φ
      · rw [ite_eq_left hy]
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        have hx' := mem_Ico.mp hx
        have ht' : φ x ∈ Ico (0:ℤ) (a*t:ℕ) := by
          rw [mem_Ico,Nat.cast_mul]
          exact ⟨mul_nonneg hp.le hx'.1,mul_lt_mul_of_pos_left hx'.2 hp⟩
        rw [ite_eq_left ht',imageExtension_apply hi.injOn f hx]
        exact (he x hx).symm
      rw [ite_eq_right hy]
      split
      next hh =>
        symm
        apply hg _ hh
        rintro ⟨x,rfl⟩
        rw [mem_Ico,Nat.cast_mul] at hh
        exact hy (mem_image.mpr ⟨x,mem_Ico.mpr
          ⟨nonneg_of_mul_nonneg_right hh.1 hp,(mul_lt_mul_iff_right₀ hp).mp hh.2⟩,rfl⟩)
      rfl

def coeff (d : ℕ) := 1 / ((d:ℝ)+2)^(d+2)

theorem coeff_pos (d : ℕ) : 0 < coeff d := by unfold coeff;positivity

theorem transport (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ m)
    {L : ℕ} {F G : ℕ → ℂ}
    (hf : ∀ x ∈ Ico (0:ℤ) m, t ≤ x → F (l+x.toNat) = 0)
    (he : ∀ x ∈ Ico (0:ℤ) t, G (L+(a*x:ℤ).toNat) = F (l+x.toNat))
    (hg : ∀ y ∈ Ico (0:ℤ) (a*t:ℕ), ¬ (a:ℤ) ∣ y → G (L+y.toNat) = 0) (d : ℕ) :
    coeff d * blockGowers (d+1) F l m ^ (2^(d+1)) ≤
      (a:ℝ)^(d+2) * blockGowers (d+1) G L (a*t) ^ (2^(d+1)) := by
  have hm := ht.trans_le ht'
  have hat := Nat.mul_pos ha ht
  have h₀ (u : ℕ) (hu : 0 < u) (V : ℕ → ℂ) (j : ℕ) :
      (Nat.card (SupportedCube (d+1) (Ico (0:ℤ) u : Set ℤ)):ℝ) *
        blockGowers (d+1) V j u ^ (2^(d+1)) =
      (supportedCubeSum (d+1) (Ico (0:ℤ) u : Set ℤ) (fun _ x => V (j+x.toNat))).re :=
    finiteSupportGowersNorm_pow_mul_count
      (integerInterval_reflectsPairSums (3*u+1) 0 u (by omega))
      (show (Ico (0:ℤ) u).Nonempty from ⟨0,mem_Ico.mpr (by omega)⟩) d _
  have h₁ (u : ℕ) (hu : 0 < u) :
      coeff d * (u:ℝ)^(d+2) ≤ Nat.card (SupportedCube (d+1) (Ico (0:ℤ) u : Set ℤ)) ∧
      (Nat.card (SupportedCube (d+1) (Ico (0:ℤ) u : Set ℤ)):ℝ) ≤ u^(d+2) := by
    let : NeZero u := ⟨hu.ne'⟩
    simpa only [coeff,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,zero_add] using
      integerInterval_cubeCount_bounds 0 u (d+1)
  have he' := stretch_sum (f:=fun x => F (l+x.toNat)) (g:=fun x => G (L+x.toNat))
    ha ht' hf he hg (d+1)
  apply le_of_mul_le_mul_left _ (pow_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m) (d+2))
  rw [← mul_assoc,mul_comm _ (coeff d)]
  refine (mul_le_mul_of_nonneg_right (h₁ m hm).1
    (pow_nonneg (blockGowers_nonneg _ _ _ _) _)).trans ?_
  rw [h₀ m hm F l,he',← h₀ (a*t) hat G L,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (blockGowers_nonneg _ _ _ _) _)
  refine (h₁ _ hat).2.trans ?_
  rw [Nat.cast_mul,mul_pow,mul_comm]
  gcongr

end Stretch

end
end AffineElliott
end
