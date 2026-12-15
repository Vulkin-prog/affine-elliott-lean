module

public import AffineElliott.WeylLinear

/-! # Uniform rational approximation with one denominator fixed before the sample -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {d P q H : ℕ} {I : Finset ℕ} {X L δ K : ℝ} {p : Polynomial ℝ} {u : ℕ → ℂ}

def RationalBox (d q : ℕ) (X K : ℝ) (p : Polynomial ℝ) :=
  ∀ j : ℕ, 0 < j → j ≤ d → intGap (q*p.coeff j) ≤ K/X^j

def UniformWeyl (d : ℕ) :=
  ∀ (P : ℕ), 0 < P → ∀ L : ℝ, 0 ≤ L → ∀ δ : ℝ, 0 < δ →
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ X : ℝ in atTop, ∀ I : Finset ℕ, InScale X I →
        ∀ u : ℕ → ℂ, WeylWeight I X P L u →
        ∀ p : Polynomial ℝ, p.natDegree ≤ d → δ*X ≤ ‖∑ n ∈ I, polyTwist u p n‖ →
          RationalBox d q X K p

theorem large_step (hi : InScale X I) (hx : 1 ≤ X) (hδ : 0 < δ)
    (hu : WeylWeight I X P L u) (hb : δ*X ≤ ‖∑ n ∈ I, polyTwist u p n‖)
    (hH : 0 < H) (he : 24/δ^2 < (H:ℝ)) (n : ℕ) (hn : (↑(H*n):ℝ) ≤ X) :
    ∃ r : ℕ, 0 < r ∧ r ≤ H ∧ δ^2/6 * X ≤
      ‖∑ x ∈ overlap I (r*n), polyTwist (stepWeight u (r*n)) (polyStep (↑(r*n):ℝ) p) x‖ := by
  have hx₀ := zero_lt_one.trans_le hx
  by_contra! hf
  have h := shift_square hi hx (polyTwist_bound hu.bound p) hH hn
    (show 0 ≤ δ^2/6*X by positivity) (fun r hr hr' => by rw [shiftSum_polyTwist]; exact (hf _ hr hr').le)
  have h₁ : 2*X/H < δ^2/12 * X := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp he) hx₀]
  have h₂ := (pow_le_pow_left₀ (by positivity) hb 2).trans h
  linarith only [h₂,mul_lt_mul_of_pos_left h₁ hx₀,
    show 0 < δ^2 * X^2 by positivity]

/-- Take a short grid of shifts separately for every spacing n.
A common factorial absorbs which multiplier was selected. -/
theorem UniformWeyl.leading (h : UniformWeyl d) (hd : 0 < d) (hP : 0 < P)
    (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ X : ℝ in atTop, ∀ I : Finset ℕ, InScale X I →
        ∀ u : ℕ → ℂ, WeylWeight I X P L u →
        ∀ p : Polynomial ℝ, p.natDegree ≤ d+1 → δ*X ≤ ‖∑ n ∈ I, polyTwist u p n‖ →
          intGap (q*p.coeff (d+1)) ≤ K/X^(d+1) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (24/δ^2)
  have hH₀ : 0 < H := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hH)
  obtain ⟨q,hq,K,hK,hw⟩ := h P hP (L+L) (by positivity) (δ^2/6) (by positivity)
  let D := H.factorial*q*(d+1)
  let B : ℝ := H.factorial * K
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨D,by unfold D; positivity,2*H*B,by positivity,?_⟩
  filter_upwards [hw,eventually_ge_atTop 1,eventually_ge_atTop (2*(H:ℝ)),eventually_gt_atTop (4*B)]
    with Y hy hx hY hB' I hi u hu p hp hb
  apply intGap_dense_grid hH₀ hd hY hB hB'
  intro n _ hn
  obtain ⟨r,hr,hr',he⟩ := large_step hi hx hδ hu hb hH₀ hH n hn
  have hs := hy _ (hi.overlap _) _ (hu.step _) _ (polyStep_degree hp _) he d hd le_rfl
  rw [polyStep_top hp] at hs
  let t := n * ((q:ℝ) * (↑(d+1):ℝ) * p.coeff (d+1))
  have hr₁ : intGap (r*t) ≤ K/Y^d := by
    refine le_trans (le_of_eq (congrArg intGap ?_)) hs
    dsimp [t]
    push_cast
    ring
  have he' := (intGap_enlarge hr (Nat.dvd_factorial hr hr') t).trans
    (mul_le_mul_of_nonneg_left hr₁ (Nat.cast_nonneg H.factorial))
  rw [← mul_div_assoc] at he'
  refine le_trans (le_of_eq (congrArg intGap ?_)) he'
  dsimp [D,t]
  push_cast
  ring

theorem UniformWeyl.succ (h : UniformWeyl d) (hd : 0 < d) : UniformWeyl (d+1) := by
  intro P hP L hL δ hδ
  obtain ⟨q,hq,K,hK,hq'⟩ := h.leading hd hP hL hδ
  have hh : 0 ≤ L+powerCost d K := by unfold powerCost; positivity
  obtain ⟨r,hr,D,hD,hr'⟩ := h (P*q) (by positivity) _ hh δ hδ
  refine ⟨q*r,by positivity,(↑(q*r):ℝ)*max K D,by positivity,?_⟩
  filter_upwards [hq',hr',eventually_gt_atTop 0] with Y hy hy' hx I hi u hu p hp hb j hj hj'
  have he := hy _ hi _ hu _ hp hb
  rcases hj'.eq_or_lt with rfl|hj''
  · exact (intGap_enlarge hq (dvd_mul_right q r) _).trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (he.trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))) (by positivity))
  have hu' := hu.mul (weyl_power hi hx hq he)
  have hn := hy' _ hi _ hu' _ (dropPower_degree hp) (by rw [dropPower_twist]; exact hb)
    j hj (Nat.le_of_lt_succ hj'')
  rw [dropPower_coeff _ hj''] at hn
  exact (intGap_enlarge hr (dvd_mul_left r q) _).trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hn.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))) (by positivity))

/-- The denominator may be fixed depending only on the degree, threshold,
period and Lipschitz bound, uniformly in the interval, weight and polynomial. -/
theorem weighted_weyl (d : ℕ) : UniformWeyl d := by
  induction d with
  | zero =>
    intro P _ L _ δ _
    exact ⟨1,one_pos,0,le_rfl,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ hj hj' => by omega⟩
  | succ d ih =>
    by_cases hd : 0 < d
    · exact ih.succ hd
    have h := Nat.eq_zero_of_le_zero (le_of_not_gt hd)
    subst d
    intro P hP L hL δ hδ
    refine ⟨P,hP,(2*L*P+4*P)/(4*δ),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop 1] with X hx I hi u hu p hp hb j hj hj'
    rw [show j=1 by omega,pow_one]
    exact linear_inverse hi hx hδ hu hL hp hb

end
end AffineElliott
end
