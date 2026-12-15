module

public import AffineElliott.Halasz
public import Chowla.PrimeTwist.Characters

/-! # Comparison of character twists at a common level -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open DirichletCharacter
open Chowla.PrimeTwist.Spectrum (conj_char)

variable {q b : ℕ} {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ b}

/-- Equality as characters after lifting both to the product level. -/
def Aligned (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) : Prop :=
  changeLevel (dvd_mul_right q b) χ = changeLevel (dvd_mul_left b q) ψ

def quotientChar (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b) :
    DirichletCharacter ℂ (q*b) :=
  changeLevel (dvd_mul_right q b) χ * (changeLevel (dvd_mul_left b q) ψ)⁻¹

theorem quotient_principal : quotientChar χ ψ = 1 ↔ Aligned χ ψ :=
  mul_inv_eq_one

theorem Aligned.conductors [NeZero q] [NeZero b] (h : Aligned χ ψ) :
    χ.conductor = ψ.conductor := by
  rw [← χ.conductor_changeLevel (dvd_mul_right q b),h,
      ψ.conductor_changeLevel (dvd_mul_left b q)]

theorem Aligned.descend [NeZero q] [NeZero b] (h : Aligned χ ψ) (hχ : χ.IsPrimitive) :
    ∃ hd : q ∣ b, changeLevel hd χ = ψ := by
  have hd : q ∣ b := by rw [← (isPrimitive_def χ).mp hχ,h.conductors]; exact ψ.conductor_dvd_level
  refine ⟨hd,changeLevel_injective (dvd_mul_left b q) ?_⟩
  rw [← changeLevel_trans]
  exact h

theorem Aligned.unique [NeZero q] (h : Aligned χ ψ) (hχ : χ.IsPrimitive)
    [NeZero b] (hψ : ψ.IsPrimitive) : q = b ∧ HEq χ ψ := by
  have e : q = b := ((isPrimitive_def χ).mp hχ).symm.trans
    (h.conductors.trans ((isPrimitive_def ψ).mp hψ))
  subst b
  exact ⟨rfl,heq_of_eq (changeLevel_injective (dvd_mul_left q q) h)⟩

theorem changed_value (χ : DirichletCharacter ℂ q) (hd : q ∣ b) {n : ℕ} (hn : n.Coprime b) :
    changeLevel hd χ n = χ n := by
  have h := χ.changeLevel_eq_cast_of_dvd hd (ZMod.unitOfCoprime n hn)
  rwa [ZMod.coe_unitOfCoprime,ZMod.cast_natCast hd] at h

theorem primitive_value (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n.Coprime q) :
    χ.primitiveCharacter n = χ n := by
  rw [← changed_value _ χ.conductor_dvd_level hn,χ.changeLevel_primitiveCharacter]

theorem arch_quotient (s t : ℝ) (n : ℕ) : arch (s-t) n = arch s n * conj (arch t n) := by
  simp only [arch,← Complex.exp_conj,← Complex.exp_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub]
  congr 1
  ring

theorem twist_quotient [NeZero q] [NeZero b] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ b)
    (s t : ℝ) {n : ℕ} (hn : 0 < n) (hc : n.Coprime (q*b)) :
    twist (quotientChar χ ψ) (s-t) n = twist χ s n * conj (twist ψ t n) := by
  have h := conj_char (changeLevel (dvd_mul_left b q) ψ) (n : ZMod (q*b))
  simp only [twist,← arch_eq hn,quotientChar,MulChar.mul_apply,← h,
    changed_value _ _ hc,arch_quotient,map_mul]
  ring

/-- Triangle bound with a disk-valued common center, including at nonunits. -/
theorem discrepancy_triangle {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    1-(b*conj c).re ≤ 2*(1-(a*conj b).re) + 2*(1-(a*conj c).re) := by
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re*z.re + z.im*z.im ≤ 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg _) hz
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [hn a ha,hn b hb,hn c hc,sq_nonneg (2*a.re-b.re-c.re),
    sq_nonneg (2*a.im-b.im-c.im)]

theorem discrepancy_symm (a b : ℂ) : (a * conj b).re = (b * conj a).re := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

end
end AffineElliott
end
