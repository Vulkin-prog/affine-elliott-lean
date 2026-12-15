module

public import AffineElliott.WordNetBound
public import AffineElliott.SeparatedExponential
public import AffineElliott.LocalUniformity

/-! # The local cancellation principle for all subexponential tests and Gowers norms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {D m : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ} {δ : ℝ}
    {S : Finset (ℕ → ℂ)} {W : WordFamily}

theorem wordScore_sum (hX : Tendsto X atTop atTop)
    (hV : SeparatedMoments D X V) (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hs : ∀ w ∈ S, ∀ j, ‖w j‖ ≤ 1) (m : ℕ) (δ : ℝ) :
    ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i), wordScore S D m δ (V i) x) ≤
      S.card * (D:ℝ) * 4 * (3 * exp (m * (δ^2/2)) * X i) := by
  have he : ∀ᶠ i in atTop, ∀ q : WordQuery S D,
      (∑ x ∈ closedDyad (X i), exp ((∑ j : Fin m,
        (queryWeight m q j * V i (x+classPositions D m q.2.1 j)).re) * δ)) ≤
      3 * exp (m * (δ^2/2)) * X i := by
    refine Filter.eventually_all.mpr fun q => ?_
    simpa only [Fintype.card_fin] using
      hV.exponential hX (classPositions_gap D m q.2.1) (queryWeight m q) δ
        (hb.mono fun i hi x j => queryWeight_bound hs hi m q j _)
  filter_upwards [he] with i hi
  unfold wordScore
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun q _ => hi q).trans_eq ?_
  simp only [nsmul_eq_mul, card_univ, WordQuery, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_bool]
  push_cast
  ring

/-- Uniform in the starting point after averaging over all starts. The
fixed net, its cardinality and the word length precede the limit in X. -/
theorem short_word_sum (hX : Tendsto X atTop atTop)
    (hV : SeparatedMoments D X V) (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hD : 0 < D) (hm : 0 < m) (hδ : 0 < δ) (hs : WordNet S (W.words (D*m)) (D*m) δ)
    (hc : (S.card:ℝ) ≤ exp (m * (δ^2/4))) :
    ∀ᶠ i in atTop, (∑ x ∈ closedDyad (X i), blockWord W (V i) x (D*m)) ≤
      (12*δ + 24*D*exp (-(m * (δ^2/4)))) * X i := by
  filter_upwards [wordScore_sum hX hV hb hs.1 m δ, hX.eventually_ge_atTop 1, hb] with i hi hx hbi
  have hh := sum_le_sum (s := closedDyad (X i)) fun x _ =>
    blockWord_score hbi hD hm hδ hs x
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hh
  have hx' : 0 ≤ X i := by linarith
  have h1 := mul_le_mul_of_nonneg_right (closedDyad_card hx) (show 0 ≤ 6*δ by positivity)
  have h2 := hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg D))
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
  refine hh.trans ((add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_)
  rw [show -(m*(δ^2/4)) = (m*(δ^2/4)+m*(δ^2/2))-m*δ^2 by ring, exp_sub, exp_add]
  ring

theorem short_word_small (hX : Tendsto X atTop atTop)
    (hV : SeparatedMoments D X V) (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hD : 0 < D) (W : WordFamily) (ε : ℝ) (hε : 0 < ε) :
    ∃ h : ℕ, 0 < h ∧ ∀ᶠ i in atTop,
      (∑ x ∈ closedDyad (X i), blockWord W (V i) x h) ≤ ε * X i := by
  let δ := ε/24
  have hδ : 0 < δ := by unfold δ; positivity
  have h1 : Tendsto (fun m : ℕ => D*m) atTop atTop :=
    tendsto_id.const_mul_atTop' hD
  have h2 : Tendsto (fun m : ℕ => 24*(D:ℝ)*exp (-(m*(δ^2/4)))) atTop (𝓝 0) := by
    have hl : Tendsto (fun m : ℕ => (m:ℝ)*(δ^2/4)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hl)).const_mul (24*(D:ℝ))
  obtain ⟨m, ⟨hm,hm'⟩,S,hs,hc⟩ := (((eventually_gt_atTop (0:ℕ)).and
    (h2.eventually_le_const (half_pos hε))).and
      (h1.eventually (W.entropy δ hδ ((δ^2/4)/D) (by positivity)))).exists
  change (S.card:ℝ) ≤ exp (δ^2/4/D * ↑(D*m)) at hc
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (D:ℝ) ≠ 0),
    mul_comm] at hc
  refine ⟨D*m, Nat.mul_pos hD hm, ?_⟩
  filter_upwards [short_word_sum hX hV hb hD hm hδ hs hc, hX.eventually_ge_atTop 0] with i hi hx
  exact hi.trans (mul_le_mul_of_nonneg_right (by dsimp [δ] at *; linarith) hx)

theorem separated_local_words (hX : Tendsto X atTop atTop) {H : ℕ → ℕ}
    (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (hD : 0 < D)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2) (hv : SeparatedMoments D X V) :
    LocalSmall X H C (fun i => blockWord W (V i)) := by
  apply localSmall_of_majorants hX hH (by norm_num : (0:ℝ) < 2)
    (hb.mono fun _ hi a m _ _ => blockWord_bound hi W a m)
  intro δ hδ
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨h,hh,hs⟩ := short_word_small hX hv hb hD W ε hε
  refine ⟨6*h, ?_⟩
  filter_upwards [hb, hs] with i hbi hi
  refine ⟨fun x => blockWord W (V i) x h, fun x => blockWord_nonneg hbi W _ _, hi, ?_⟩
  intro a m hm _ hlarge
  exact (mul_le_mul_of_nonneg_right hlarge.le (Nat.cast_nonneg _)).trans
    (blockWord_windows hbi W a m h hm hh)

def localTest (W : WordFamily) (s : ℕ) (f : ℕ → ℂ) (a m : ℕ) :=
  blockWord W f a m + blockGowers s f a m

/-- The analytic part of Theorem 6.2 for arbitrary complex triangular
arrays with the separated moment property. Both tests use the same J. -/
theorem local_of_separated (hX : Tendsto X atTop atTop) {H : ℕ → ℕ}
    (hH : Tendsto H atTop atTop) (C : ℝ) (W : WordFamily) (d : ℕ) (hD : 0 < D)
    (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2) (hv : SeparatedMoments D X V) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1) (V i)) / X i)
      atTop (𝓝 0) :=
  LocalSmall.limit hX ((separated_local_words hX hH C W hD hb hv).add
    (separated_local_gowers hX hH C d hb hv) (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) ≤ 2)
      (hb.mono fun _ hi a m _ _ => ⟨blockWord_bound hi W a m,
        blockGowers_le_two _ _ _ fun x _ => hi x⟩))

end
end AffineElliott
end
