module

public import AffineElliott.MoveMoments

/-! # Recovering the missing height from the doubled resonance -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X Y K ε α : ℝ} {w : ℕ → ℂ}

def fill (t : Fin k → ℝ) : Fin (k+1) → ℝ := Fin.cons (-∑ j, t j) t

def reflect (t : Fin k → ℝ) (i : Fin (2*k)) :=
  if (index k i).1 then -t (index k i).2 else t (index k i).2

def gap (p q l : ℕ) := ((p:ℝ)^l)⁻¹ - ((q:ℝ)^l)⁻¹

theorem gap_ne {l : ℕ} (hne : p ≠ q) (hl : l ≠ 0) : gap p q l ≠ 0 := by
  intro h
  have he := inv_injective (sub_eq_zero.mp h)
  exact hne (Nat.cast_injective (R:=ℝ) ((pow_left_inj₀ (by positivity) (by positivity) hl).mp he))

def loss (p q k : ℕ) := shiftRadius (fun l : Fin (k+1) => |gap p q l.val|⁻¹)

theorem loss_ge (p q k : ℕ) : 1 ≤ loss p q k := shiftRadius_ge _

theorem identity (v : Fin (k+1) → ℝ) (p q : ℕ) (t : Fin k → ℝ)
    (l : Fin (k+1)) (hl : l.val ≠ 0) :
    (∑ j, (roots v p q j + -v 0)^l.val * reflect t j) =
      gap p q l.val * moment (fun j => v j + -v 0) (fill t) l := by
  let f (z : Bool × Fin k) := (center v z.2 / (side p q z.1:ℝ))^l.val *
    (if z.1 then -t z.2 else t z.2)
  have he (j) : (roots v p q j + -v 0)^l.val * reflect t j = f (index k j) := by
    simp only [roots,reflect,f,add_comm (v 0),add_neg_cancel_right]
  simp only [he]
  rw [Equiv.sum_comp (index k) f,Fintype.sum_prod_type,Fintype.sum_bool,moment,Fin.sum_univ_succ]
  simp only [f,side,Bool.false_eq_true,↓reduceIte,add_neg_cancel,zero_pow hl,zero_mul,
    zero_add,fill,Fin.cons_succ,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [div_pow,div_pow,div_eq_mul_inv,div_eq_mul_inv,center,sub_eq_add_neg,gap]
  ring

theorem recover_centered {v : Fin (k+1) → ℝ} {t : Fin k → ℝ}
    (hk : 0 < k) (hne : p ≠ q) (hx : 1 ≤ X) (hK : 0 ≤ K)
    (h : Resonance (fun i => roots v p q i + -v 0) (reflect t) X K) :
    Resonance (fun i => v i + -v 0) (fill t) X (loss p q k*K) := by
  intro l
  have hx' := zero_le_one.trans hx
  have hL := zero_le_one.trans (loss_ge p q k)
  by_cases hl : l.val = 0
  · simpa [moment,hl,fill,Fin.sum_univ_succ] using (mul_nonneg hL hK)
  have h' : |∑ j, (roots v p q j + -v 0)^l.val * reflect t j| ≤ K*X^l.val :=
    h ⟨l.val,by omega⟩
  rw [identity _ _ _ _ _ hl,abs_mul] at h'
  have hg := abs_pos.mpr (gap_ne hne hl)
  have h₁ : |gap p q l.val|⁻¹ ≤ loss p q k :=
    (le_abs_self _).trans (shiftRadius_bound (fun l : Fin (k+1) => |gap p q l.val|⁻¹) l)
  rw [mul_assoc]
  exact (le_inv_mul_iff₀ hg |>.mpr h').trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity))

/-- After the two occurrences at each site have been aligned, the
zeroth moment is supplied exactly and each higher moment costs a fixed
reciprocal gap. -/
theorem recover (v : Fin (k+1) → ℝ) (hk : 0 < k) (hne : p ≠ q) (hK : 1 ≤ K) :
    ∃ B : ℝ, K ≤ B ∧ ∀ X : ℝ, 1 ≤ X → ∀ T : Fin (2*k) → ℝ,
      Resonance (roots v p q) T X K → ∀ t : Fin k → ℝ,
      (∀ j, |reflect t j-T j| ≤ 400) → Resonance v (fill t) X B := by
  let B := K + momentWeight (roots v p q)*400
  let C := translationCost (2*k) (-v 0)*B
  let D := loss p q k*C
  have hb : K ≤ B := le_add_of_nonneg_right (by unfold momentWeight;positivity)
  have hb' := (zero_le_one.trans hK).trans hb
  have hc : B ≤ C := le_mul_of_one_le_left hb' (translationCost_ge _ _)
  have hc' := hb'.trans hc
  have hd : C ≤ D := le_mul_of_one_le_left hc' (loss_ge _ _ _)
  have hd' := hc'.trans hd
  refine ⟨translationCost (k+1) (v 0) * D,hb.trans (hc.trans (hd.trans
    (le_mul_of_one_le_left hd' (translationCost_ge _ _)))),?_⟩
  intro X hx T h t ht
  have h₁ := (h.adjust hx (by norm_num) ht).translate hx hb' (-v 0)
  have h₂ := recover_centered hk hne hx hc' h₁
  simpa only [neg_add_cancel_right] using h₂.translate hx hd' (v 0)

end Paired

end
end AffineElliott
end
