module

public import AffineElliott.PairAlignment

/-! # The first Kátai step at fixed dilations -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X Y K ε α : ℝ} {w : ℕ → ℂ}

theorem scales (hp : 0 < p) (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, 1 < Katai.pairScale p q * X ∧
      1 ≤ log (Katai.pairScale p q * X) ∧ Katai.pairScale p q * X ≤ X ∧
      X ≤ (Katai.pairScale p q * X)^2 := by
  have hp' := Katai.pairScale_pos hp q
  have ht := tendsto_id.const_mul_atTop hp'
  filter_upwards [ht.eventually_gt_atTop 1,(tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    eventually_ge_atTop (0:ℝ),(tendsto_id.const_mul_atTop (pow_pos hp' 2)).eventually_ge_atTop 1]
    with X h h' hx hx'
  refine ⟨h,h',mul_le_of_le_one_left hx (Katai.pairScale_le hp hq),?_⟩
  rw [mul_pow,sq X,← mul_assoc]
  exact le_mul_of_one_le_left hx hx'

def Captured (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (p q M d : ℕ) (α ε X B : ℝ) :=
  ∀ s : Fin k → GeneralSite, (∀ j, (s j).admissible X α) →
    ∀ w : ℕ → ℂ, Weight M w → Katai.PairBlock d (a 0) (b 0) p q
    (mask X (tailRow a b (fun j => (s j).value) w)) X ε →
      Preliminary (beta a b) s X B

theorem capture (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b) (hk : 0 < k)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hε : 0 < ε)
    (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q)
    (hep : (p:ZMod (a 0)) = 1) (heq : (q:ZMod (a 0)) = 1)
    (hf : Forms (slope a p q) (shift a b p q)) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ X : ℝ in atTop, Captured a b p q M d α ε X B := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (pairOrder_pos d).ne'
  obtain ⟨K,hK,h⟩ := block_inverse hGRH hf hM (half_pos hα) (by linarith) r hε hε
  have hi := hf.2.2
  rw [beta_eq ha hp hq hep heq] at hi
  obtain ⟨L,hL,h'⟩ := align hGRH hk hne hi (by linarith : 1 ≤ K+4*(2:ℕ)) hα hu
  filter_upwards [eventually_ge_atTop L] with B hb
  have ht := tendsto_id.const_mul_atTop (Katai.pairScale_pos hp q)
  filter_upwards [scales hp hq,ht.eventually h,h',tendsto_log_atTop.eventually_ge_atTop 2]
    with X hxy h₁ h₂ hl s hs w hw hgood
  let Y := Katai.pairScale p q*X
  obtain ⟨hy,hy',hyx,hxy'⟩ := hxy
  have hx : 1 ≤ X := hy.le.trans hyx
  have h₀ := zero_lt_one.trans hy
  have hyx' : Y ≤ X^2 := hyx.trans (by nlinarith)
  let S := fun j => (both s j).trim Y
  have hs' (j) : (both s j).admissible X α := hs _
  have hS (j) : (S j).admissible Y (α/2) := trim_range hα hu hl h₀ hy' hyx' (hs' j)
  obtain ⟨u,m,_,hm,hI,hJ,hg⟩ := hgood
  rw [hr] at hg
  have hme : ε*Y ≤ m := (mul_le_mul_of_nonneg_left hyx hε.le).trans hm
  have he : ε ≤ blockGowers (r+1) (markedRow (slope a p q) (shift a b p q) S
      (weight M (a 0) (b 0) p q w)) u m := by
    exact hg.trans_eq (blockGowers_congr (fun n hn =>
      (both_row (Y:=Y) a b hw s (zero_lt_one.trans_le hx) (hJ n hn).1 (hJ n hn).2).symm))
  obtain ⟨T,hT,hc⟩ := h₁ S hS _ (weight_ok hw _ _ _ _) u m hme hI he
  rw [beta_eq ha hp hq hep heq] at hT
  refine (h₂ s hs ⟨T,(hT.later (zero_le_one.trans hK) h₀.le hyx).enlarge
    (zero_le_one.trans hx) (by linarith),?_⟩).enlarge (zero_le_one.trans hx) hb
  exact fun j => trim_close (s:=both s j) hy ((hs' j).2.trans hxy') (hc j)

end Paired

end
end AffineElliott
end
