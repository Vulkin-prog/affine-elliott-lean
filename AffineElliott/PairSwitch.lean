module

public import AffineElliott.PairTransfer

/-! # The three comparisons needed after inserting a free multiplier -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem blockGowers_sub (d : ℕ) (f g : ℕ → ℂ) (a m : ℕ) :
    blockGowers (d+1) (fun n => f n - g n) a m ≤
      blockGowers (d+1) f a m + blockGowers (d+1) g a m := by
  have h := blockGowers_add d f (fun n => (-1:ℂ)*g n) a m
  rw [blockGowers_scale,norm_neg,norm_one,one_mul] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X : ℕ → ℝ} {D w : ℕ → ℕ → ℂ} {F G : ℕ → Fin k → ℕ → ℂ}
    {ε δ : ℝ}

def blend (F G : Fin k → ℕ → ℂ) (r : Bool → Bool) (e : Bool) :=
  if r e then F else G

def contrast (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (p q M : ℕ)
    (F G : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (r : Bool → Bool) :=
  rowDifference (slope a p q) (shift a b p q) (mix (blend F G r)) (mix (fun _ => G))
    (weight M (a 0) (b 0) p q w)

theorem contrast_small (ha : Forms (slope a p q) (shift a b p q))
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (h : SwitchRule X M F G) (hf : ∀ᶠ i in atTop, ∀ j n, ‖F i j n‖ ≤ 1)
    (hg : ∀ᶠ i in atTop, ∀ j n, ‖G i j n‖ ≤ 1)
    (d : ℕ) (hε : 0 < ε) (hδ : 0 < δ) (r : Bool → Bool) :
    ∀ᶠ i in atTop, ∀ u t : ℕ, ε * X i ≤ t → Ico u (u+t) ⊆ closedDyad (X i) →
      blockGowers (d+1) (contrast a b p q M (F i) (G i) (w i) r) u t < δ := by
  have h' := h.switched (fun j => (index k j).2) (fun j => (index k j).1)
    (fun j => r (index k j).1)
  refine h'.blocks ha hX (w:=fun i => weight M (a 0) (b 0) p q (w i))
    (fun i => weight_ok (hw i) _ _ _ _) ?_ ?_ d hε hδ
  · filter_upwards [hf,hg] with i hi hi' j n
    rw [switched,conjChoice_norm]
    split
    · exact hi _ _
    exact hi' _ _
  filter_upwards [hg] with i hi j n
  rw [chosen,conjChoice_norm]
  exact hi _ _

def halfDifference (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ)
    (F G : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (n : ℕ) :=
  (tailRow a b F w n - tailRow a b G w n)/2

theorem expand {F G : Fin k → ℕ → ℂ} {w : ℕ → ℂ} {x : ℝ}
    (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (hw : Weight M w) {n : ℕ} (hx : 0 < x)
    (hp : primeArg (a 0) (b 0) p n ∈ closedDyad x)
    (hq : primeArg (a 0) (b 0) q n ∈ closedDyad x) :
    doubleRow (a 0) (b 0) p q (mask x (halfDifference a b F G w)) n =
      ((contrast a b p q M F G w (fun _ => true) n -
        contrast a b p q M F G w (fun e => !e) n - contrast a b p q M F G w id n)/2)/2 := by
  have hp' := Nat.cast_pos.mp (hx.trans_le ((closedDyad_inScale hx.le).2 _ hp).1)
  have hq' := Nat.cast_pos.mp (hx.trans_le ((closedDyad_inScale hx.le).2 _ hq).1)
  simp only [doubleRow,mask,ite_eq_left hp,ite_eq_left hq,contrast,rowDifference,
    mix_row a b hw _ hp' hq',blend,Bool.not_false,Bool.not_true,id_eq,Bool.false_eq_true,
    ↓reduceIte,halfDifference,map_div₀,map_sub,map_ofNat]
  ring

theorem kill_pair (ha : Forms (slope a p q) (shift a b p q)) (hp : 0 < p) (hq : 0 < q)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (h : SwitchRule (fun i => Katai.pairScale p q * X i) M F G)
    (hf : ∀ᶠ i in atTop, ∀ j n, ‖F i j n‖ ≤ 1)
    (hg : ∀ᶠ i in atTop, ∀ j n, ‖G i j n‖ ≤ 1) (d : ℕ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ¬ Katai.PairBlock d (a 0) (b 0) p q
      (mask (X i) (halfDifference a b (F i) (G i) (w i))) (X i) ε := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (pairOrder_pos d).ne'
  have hb := contrast_small ha (hX.const_mul_atTop (Katai.pairScale_pos hp q))
    hw h hf hg s hε (by positivity : 0 < ε/3)
  filter_upwards [hb (fun _ => true),hb (fun e => !e),hb id,hX.eventually_gt_atTop 0]
    with i h₁ h₂ h₃ hx hi
  obtain ⟨u,t,_,ht,hI,hJ,hl⟩ := hi
  have ht' := (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hx.le (Katai.pairScale_le hp hq)) hε.le).trans ht
  let T := contrast a b p q M (F i) (G i) (w i)
  let V := fun n => T (fun _ => true) n - T (fun e => !e) n
  let Z := fun n => V n - T id n
  have he : blockGowers (s+1) Z u t < ε := by
    refine (blockGowers_sub s V (T id) u t).trans_lt ?_
    have hv : blockGowers (s+1) V u t < ε/3+ε/3 :=
      (blockGowers_sub s _ _ u t).trans_lt (add_lt_add (h₁ _ _ ht' hI) (h₂ _ _ ht' hI))
    exact (add_lt_add hv (h₃ _ _ ht' hI)).trans_eq (by ring)
  rw [hs] at hl
  have he' := blockGowers_congr (d:=s+1) (u:=u) (r:=t) (G:=fun n => (Z n/2)/2)
    (fun n hn => expand (F:=F i) (G:=G i) a b (hw i) hx (hJ n hn).1 (hJ n hn).2)
  exact he.not_ge ((hl.trans_eq he').trans ((blockGowers_half s _ u t).trans (blockGowers_half s _ u t)))

end Paired

end
end AffineElliott
end
