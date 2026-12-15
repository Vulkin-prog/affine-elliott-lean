module

public import AffineElliott.SpreadForms

/-! # Centering and product comparisons on arbitrary systems of separated translates -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k t M : ℕ} {ι : Type} [Fintype ι] {X : ℕ → ℝ}
    {a : Fin k → ℕ} {b : Fin k → ℤ} {w : ℕ → ℕ → ℂ}

def maskSign (r : ι → Bool) : ℂ := ∏ l, if r l then (1:ℂ) else -1

theorem maskSign_sum (ι : Type) [Fintype ι] [Nonempty ι] :
    (∑ r : ι → Bool, maskSign r) = 0 := by
  have h := Fintype.prod_sum (fun (_ : ι) (e : Bool) => if e then (1:ℂ) else -1)
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_neg_cancel, prod_const,
    card_univ, zero_pow (Fintype.card_ne_zero (α:=ι)), maskSign] using h.symm

def switched (j : Fin t → Fin k) (e r : Fin t → Bool)
    (F G : Fin k → ℕ → ℂ) (l : Fin t) (n : ℕ) :=
  conjChoice (e l) ((if r l then F else G) (j l) n)

def chosen (j : Fin t → Fin k) (e : Fin t → Bool)
    (G : Fin k → ℕ → ℂ) (l : Fin t) (n : ℕ) :=
  conjChoice (e l) (G (j l) n)

def rowDifference (a : Fin k → ℕ) (b : Fin k → ℤ) (F G : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) := siteRow a b F w n - siteRow a b G w n

theorem spread_difference (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (v : ι → ℕ) (e : ι → Bool) (F G : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :
    (∑ x ∈ I, shiftWord v e (rowDifference a b F G w) x) =
    ∑ r : ι → Bool, maskSign r * joint (spreadSlope g a) (spreadOffset g a b v)
      (switched (fun l => (g l).2) (fun l => e (g l).1) (fun l => r (g l).1) F G)
      (shiftWord v e w) I := by
  unfold joint
  simp only [mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun x _ => ?_
  let P := fun l (u : Bool) => (if u then (1:ℂ) else -1) *
    conjChoice (e l) (siteRow a b (if u then F else G) w (x+v l))
  have h : shiftWord v e (rowDifference a b F G w) x = ∏ l, ∑ u, P l u := by
    apply prod_congr rfl
    intro l _
    simp [rowDifference, P, sub_eq_add_neg]
  rw [h,Fintype.prod_sum]
  refine sum_congr rfl fun r _ => ?_
  dsimp [P]
  rw [prod_mul_distrib, spread_row g a b v e (fun l => if r l then F else G)]
  rfl

/-- Equality of main terms after any selection of observed and model
sites, with arbitrary conjugations and with the weight left in place. -/
def SwitchRule (X : ℕ → ℝ) (M : ℕ) (F G : ℕ → Fin k → ℕ → ℂ) :=
  ∀ (t : ℕ) (A : Fin t → ℕ) (B : Fin t → ℤ), Forms A B →
    ∀ (j : Fin t → Fin k) (e r : Fin t → Bool) (z : ℕ → ℕ → ℂ), (∀ i, Weight M (z i)) →
    negligible X fun i =>
      joint A B (switched j e r (F i) (G i)) (z i) (closedDyad (X i)) -
      joint A B (chosen j e (G i)) (z i) (closedDyad (X i))

theorem SwitchRule.separated {F G : ℕ → Fin k → ℕ → ℂ} {D : ℕ}
    (h : SwitchRule X M F G) (ha : Forms a b) (hgap : FormGap a b D)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i)) :
    SeparatedMoments D X (fun i => rowDifference a b (F i) (G i) (w i)) := by
  intro ι _ _ v hv e
  let g := (Fintype.equivFin (ι × Fin k)).symm
  let A := spreadSlope g a
  let B := spreadOffset g a b v
  let j := fun l => (g l).2
  let p := fun l => e (g l).1
  let z := fun i => shiftWord v e (w i)
  let J := fun i f => joint A B f (z i) (closedDyad (X i))
  let U := fun (r : ι → Bool) i => J i (switched j p (fun l => r (g l).1) (F i) (G i))
  let R := fun i => J i (chosen j p (G i))
  have hh (r : ι → Bool) : negligible X (fun i => U r i - R i) :=
    h _ _ _ (spread_forms ha hgap hv g) j p (fun l => r (g l).1) z
      (fun i => shiftWord_weight (hw i) v e)
  have he := negligible_sum hX univ (fun r i => maskSign r * (U r i - R i))
    (fun r _ => (hh r).scale _)
  apply he.congr
  refine Eventually.of_forall fun i => ?_
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, maskSign_sum, zero_mul, sub_zero]
  exact (spread_difference g a b v e (F i) (G i) (w i) _).symm

theorem joint_scalar (A : Fin t → ℕ) (B : Fin t → ℤ) (c : Fin t → ℂ)
    (F : Fin t → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :
    joint A B (fun j n => c j * F j n) w I = (∏ j, c j) * joint A B F w I := by
  simp only [joint,prod_mul_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem joint_pointwise {A : Fin t → ℕ} {B : Fin t → ℤ}
    (ha : Forms A B) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    {F G : ℕ → Fin t → ℕ → ℂ} (hh : ∀ᶠ i in atTop, ∀ j n, 0 < n →
       ‖F i j n‖ ≤ 1 ∧ ‖G i j n‖ ≤ 1 ∧ ‖F i j n-G i j n‖ ≤ 1/X i) :
    negligible X (fun i => joint A B (F i) (w i) (closedDyad (X i)) -
      joint A B (G i) (w i) (closedDyad (X i))) := by
  apply negligible_of_bound hX (K:=2*t)
  filter_upwards [hh,hX.eventually_ge_atTop 1,hX.eventually_ge_atTop (formSize A B)]
    with i hi hx hform
  have hp := lin_in_scale ha hform (closedDyad_inScale (zero_le_one.trans hx))
  have hX' := zero_lt_one.trans_le hx
  rw [joint,joint,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((t:ℝ) * (1/X i)) ?_).trans ?_)
  · intro n hn
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ((hw i).2 n)).trans ?_
    have hj (j : Fin t) := hi j _ (mem_Ioc.mp (hp n hn j)).1
    refine (prod_change _ (fun j _ => (hj j).1) (fun j _ => (hj j).2.1)).trans ?_
    exact (sum_le_card_nsmul _ _ _ fun j _ => (hj j).2.2).trans_eq (by simp)
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (closedDyad_card hx) (by positivity)).trans_eq ?_
    field_simp

/-- The initial interval mean of one with a real denominator. -/
def floorRatio (Y : ℝ) : ℂ := (⌊Y⌋₊ : ℂ) / Y

theorem floorRatio_bound {Y : ℝ} (hy : 0 < Y) : ‖floorRatio Y‖ ≤ 1 := by
  rw [floorRatio,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hy.le,
    div_le_iff₀ hy,one_mul]
  exact Nat.floor_le hy.le

theorem floorRatio_error {Y : ℝ} (hy : 0 < Y) : ‖floorRatio Y-1‖ ≤ 1/Y := by
  rw [floorRatio,div_sub_one (Complex.ofReal_ne_zero.mpr hy.ne'),
    norm_div, Complex.norm_real, Real.norm_of_nonneg hy.le, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
      (Nat.floor_le hy.le))]
  exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one Y]) hy.le

/-- Transfer a replacement with bounded prefactors and a possible single
floor ratio on each switched-out site. The total rounding cost is O(t). -/
theorem joint_scaled_switch {A : Fin t → ℕ} {B : Fin t → ℤ}
    (ha : Forms A B) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    {F G U T : ℕ → Fin t → ℕ → ℂ} {c : ℕ → Fin t → ℂ} {r : Fin t → Bool}
    (hmain : negligible X (fun i => joint A B (U i) (w i) (closedDyad (X i)) -
      joint A B (T i) (w i) (closedDyad (X i))))
    (hh : ∀ᶠ i in atTop, ∀ j, ‖c i j‖ ≤ 1 ∧ ∀ n, 0 < n →
        F i j n = c i j * U i j n ∧ ‖G i j n‖ ≤ 1 ∧
        c i j * T i j n = (if r j then 1 else floorRatio (X i)) * G i j n) :
    negligible X (fun i => joint A B (F i) (w i) (closedDyad (X i)) -
      joint A B (G i) (w i) (closedDyad (X i))) := by
  let V := fun i j n => c i j * T i j n
  have h₁ : negligible X (fun i => joint A B (F i) (w i) (closedDyad (X i)) -
      joint A B (V i) (w i) (closedDyad (X i))) := by
    have hb : ∀ᶠ i in atTop, ‖∏ j, c i j‖ ≤ 1 :=
      hh.mono fun _ h => prod_unit_bound fun j _ => (h j).1
    apply (hmain.mul_bound hb).congr
    filter_upwards [hh,hX.eventually_ge_atTop (formSize A B),hX.eventually_ge_atTop 0]
      with i hi hx hx'
    have hp := lin_in_scale ha hx (closedDyad_inScale hx')
    dsimp only [V]
    rw [mul_sub, joint_scalar A B (c i) (T i), ← joint_scalar A B (c i) (U i)]
    exact congrArg (· - _) (sum_congr rfl fun n hn => congrArg (w i n * ·)
      (prod_congr rfl fun j _ => ((hi j).2 _ (mem_Ioc.mp (hp n hn j)).1).1.symm))
  have h₂ : negligible X (fun i => joint A B (V i) (w i) (closedDyad (X i)) -
      joint A B (G i) (w i) (closedDyad (X i))) := by
    apply joint_pointwise ha hX hw
    filter_upwards [hh,hX.eventually_gt_atTop 0] with i hi hx j n hn
    obtain ⟨_,hG,hT⟩ := (hi j).2 n hn
    dsimp only [V]
    rw [hT]
    split
    · simpa using And.intro hG (show (0:ℝ) ≤ 1/X i by positivity)
    · refine ⟨?_,hG,?_⟩
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (floorRatio_bound hx)).trans hG
      · rw [← sub_one_mul, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hG).trans (floorRatio_error hx)
  exact (negligible_add h₁ h₂).congr (Eventually.of_forall fun i => by ring)

end
end AffineElliott
end
