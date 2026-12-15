module

public import AffineElliott.PairedJet

/-! # Uniform control of paired boxes with a common growing mesh -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
open scoped BigOperators

def spaced (h l : ℕ) (i : Fin h) := i.val * l

theorem spaced_max {h : ℕ} (l : ℕ) (i : Fin h) : spaced h l i ≤ h*l :=
  Nat.mul_le_mul_right l i.isLt.le

theorem spaced_range {h : ℕ} (l : ℕ) {i j : Fin h} (hij : i ≠ j) :
    (l:ℝ) ≤ |(spaced h l i:ℝ)-spaced h l j| ∧
    |(spaced h l i:ℝ)-spaced h l j| ≤ (↑(h*l):ℝ) := by
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (spaced_max l i)
  have hj := Nat.cast_le (α:=ℝ) |>.mpr (spaced_max l j)
  constructor
  · have h (a b : Fin h) (hab : a < b) : (spaced h l a:ℝ) + l ≤ spaced h l b := by
      have h₁ := Nat.mul_le_mul_right l (show a.val+1 ≤ b.val from hab)
      rw [Nat.add_mul,one_mul] at h₁
      exact_mod_cast h₁
    rcases lt_or_gt_of_ne hij with he|he
    · linarith only [h i j he,neg_le_abs ((spaced _ l i:ℝ)-spaced _ l j)]
    · linarith only [h j i he,le_abs_self ((spaced _ l i:ℝ)-spaced _ l j)]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans hi,
    (sub_le_self _ (by positivity)).trans hj⟩

theorem spaced_width (h l s : ℕ) :
    boxWidth (fun _ => spaced h l) s ≤ s*(h*l) := by
  rw [boxWidth]
  refine (sum_le_sum (g:=fun _ => h*l) fun _ _ => Finset.sup_le fun i _ => spaced_max _ i).trans_eq ?_
  simp

theorem pairedBox_disk {H : Type*} [Fintype H] [Nonempty H] (v : ℕ → H → ℕ)
    (s : ℕ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (x : ℕ) :
    (pairedBox v s f x).re ≤ 1 :=
  (Complex.re_le_norm _).trans ((pairedBox_bound v s hf x).trans_eq (one_pow _))

variable {X T B C : ℝ} {I : Finset ℕ} {k P d h l s : ℕ} {φ : ℝ → ℝ} {w : ℕ → ℂ}

def meshCost (X T : ℝ) (h l s : ℕ) := 9*X/T + s*((↑(h*l):ℝ) + 2*X/h)

/-- One induction handles all the differenced phases. Each nonzero
difference contributes at least one mesh length to the derivative scale. -/
theorem scaledJet.boxes [NeZero h] (hi : InScale X I) (h₀ : 1 ≤ X) (ht : 2 ≤ T)
    (hd : 0 < d) (hc₀ : 0 ≤ C) (hc : C ≤ T) (hx : T^(requiredPower k d) ≤ X)
    (hb₀ : 0 ≤ B) (hb : T^(switchPower k d) ≤ B * ((l:ℝ)/X)^s) (hu : B ≤ X^d)
    (hl : (↑(h*l):ℝ) ≤ X) (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w)
    (hj : scaledJet I φ k (d+s) X T B C) :
    (∑ n ∈ I, (pairedBox (fun _ => spaced h l) s (fun x => w x * wave φ x) n).re) ≤
      meshCost X T h l s := by
  have ht₀ : 0 < T := by linarith
  have hx₀ := zero_lt_one.trans_le h₀
  induction s generalizing I w φ B with
  | zero =>
    rw [pow_zero,mul_one] at hb
    simp only [pairedBox,← Complex.re_sum,meshCost,Nat.cast_zero,zero_mul,add_zero]
    exact (Complex.re_le_norm _).trans (scaledJet.sum hi h₀ ht hd hc₀ hc hx hb hu hP hp hw hj)
  | succ s ih =>
    let u := spaced h l
    let v := fun _ : ℕ => u
    let F (i j : Fin h) x := (pairedBox v s (pairShift u (fun n => w n * wave φ n) i j) x).re
    have hF (i j : Fin h) (x : ℕ) : F i j x ≤ 1 := by
      unfold F
      rw [pairShift_wave]
      apply pairedBox_disk
      intro n
      rw [norm_mul,wave_norm,mul_one]
      exact (pairShift_weight u hw i j).2 n
    have hdiag (i : Fin h) : (∑ x ∈ I, F i i x) ≤ 2*X :=
      (sum_le_card_nsmul _ _ 1 fun x _ => hF i i x).trans (by simpa using hi.card_le h₀)
    have hoff (i j : Fin h) (hij : i ≠ j) :
        (∑ x ∈ I, F i j x) ≤ meshCost X T h l s + ↑(h*l) := by
      apply (trim_sum hi (h*l) _ (hF i j)).trans (add_le_add_left _ _)
      let r := |(u i:ℝ)-u j| / X
      obtain ⟨hr,hr'⟩ := spaced_range l hij
      have hr₀ : 0 ≤ r := by unfold r; positivity
      have h₁ : T^(switchPower k d) ≤ B*r*((l:ℝ)/X)^s := by
        rw [pow_succ', ← mul_assoc] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hx₀.le) hb₀) (by positivity))
      have h₂ : B*r ≤ X^d :=
        (mul_le_of_le_one_right hb₀ ((div_le_one hx₀).mpr (hr'.trans hl))).trans hu
      have hj' := scaledJet.pair hi hj (spaced_max l i) (spaced_max l j)
      simp only [F, pairShift_wave]
      exact ih (hi.overlap _) (mul_nonneg hb₀ hr₀) h₁ h₂ (pairShift_weight u hw i j) hj'
    change (∑ n ∈ I, (pairedBox v (s+1) _ n).re) ≤ _
    simp only [pairedBox,expect_re,real_sum_expect]
    have hp' : 0 ≤ meshCost X T h l s + ↑(h*l) := by unfold meshCost; positivity
    refine (pair_expect_diagonal hp' hdiag hoff).trans_eq ?_
    unfold meshCost
    push_cast
    ring

variable {a : Fin k → ℕ} {b : Fin k → ℤ} {t : Fin k → ℝ}

def phaseRow (w : ℕ → ℂ) (φ : ℝ → ℝ) (n : ℕ) := w n * wave φ n

theorem phaseRow_bound (hw : Weight P w) (φ : ℝ → ℝ) (n : ℕ) :
    ‖phaseRow w φ n‖ ≤ 1 := by rw [phaseRow,norm_mul,wave_norm,mul_one]; exact hw.2 n

def boxFactor (k s : ℕ) := (k:ℝ)*(12+3*s)

theorem log_high_boxes [NeZero h] (ha : Forms a b) (hX : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) (ht : 2 ≤ (h:ℝ)) (hd : 0 < d)
    (hc : slopeMajorant (beta a b) (d+(s+1)) ≤ h)
    (hs : packingCost (beta a b) (d+(s+1)) < h)
    (hx : (h:ℝ)^(requiredPower k d) ≤ X)
    (hb : (h:ℝ)^(switchPower k d) ≤ momentSize (beta a b) t X * ((l:ℝ)/X)^(s+1))
    (hu : momentSize (beta a b) t X ≤ X^d)
    (hl : (↑(h*l):ℝ) ≤ X/h) (hP : 0 < P) (hp : (P:ℝ) ≤ h) (hw : Weight P w) :
    ∑ n ∈ I, (pairedBox (fun _ => spaced h l) (s+1) (phaseRow w (logPhase a b t)) n).re ≤
      boxFactor k (s+1) * (X/h) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hx₀ := zero_lt_one.trans_le h₀
  have ht₁ : 1 ≤ (h:ℝ) := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ : 0 < momentSize (beta a b) t X := by
    by_contra! hn
    exact (not_lt.mpr (hb.trans (mul_nonpos_of_nonpos_of_nonneg hn (by positivity)))) (by positivity)
  have hc₀ := zero_le_one.trans (slopeMajorant_ge (beta a b) (d+(s+1)))
  obtain ⟨u,r,m,v⟩ := scale_hierarchy k d
  have hL := (pow_le_pow_right₀ ht₁ (((u.trans r).trans m).trans v)).trans hx
  have hh := (le_self_pow₀ ht₁ (lossPower_pos k).ne').trans hL
  have hbad := slope_packing ha.2.2 hX hi hb₀ ht₁ hL (d+(s+1)) hs
  let p := fun n => (pairedBox (fun _ => spaced h l) (s+1) (phaseRow w (logPhase a b t)) n).re
  have hn (n) : 0 ≤ p n := pairedBox_nonneg _ _ _ _
  have he (J : Finset ℕ) : ‖∑ n ∈ J, (p n:ℂ)‖ = ∑ n ∈ J, p n := by
    rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => hn _)]
  rw [← he]
  refine le_trans (sparse_sum hi (by positivity) (by unfold meshCost; positivity :
      0 ≤ meshCost X h h l (s+1)) hbad ?_ ?_) ?_
  rotate_right
  · unfold meshCost boxFactor
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h' := (one_le_div ht₀).mpr hh
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [h',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (s+1))]
  · intro n
    rw [Complex.norm_real,Real.norm_of_nonneg (hn _)]
    exact pairedBox_disk _ _ (phaseRow_bound hw _) _
  intro J _ hJ hg
  rw [he]
  exact scaledJet.boxes hJ h₀ ht hd hc₀ hc hx hb₀.le hb hu
    (hl.trans (div_le_self hx₀.le ht₁)) hP hp hw (regular_log ha hX hJ t h _ hg)

end
end AffineElliott
end
