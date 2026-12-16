module

public import OAI.Combinatorics.Progressions.Estimates.CorrelationDerivative

/-! # A quadratic error for averaging out one factor of a finite abelian group

For each x the second coordinate has mean g(x) up to an error small in L¹.
The cost of replacing f by g in a cube moment is linear in that error and
quadratic in the uniform L¹ variation on the fibres. This argument applies
to both the original and the centred product in Section 7.
-/
open Finset OAI.Erdos3
open scoped BigOperators ComplexConjugate
noncomputable section
namespace AffineElliott.Fibre
@[expose] public section

variable {H G : Type*} [AddCommGroup H] [AddCommGroup G] [Fintype H] [Fintype G]
    {B δ : ℝ} {f : H × G → ℂ} {g : H → ℂ}

def error (f : H × G → ℂ) (g : H → ℂ) : ℝ :=
  𝔼 x, ‖(𝔼 y, f (x,y)) - g x‖

def cost : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, B => cost n (B^2) * ((2*B)^2 + 1 + 2*B)

theorem cost_nonneg (n : ℕ) (hB : 0 ≤ B) : 0 ≤ cost n B := by
  induction n generalizing B with
  | zero => simp [cost]
  | succ n ih => rw [cost]; exact mul_nonneg (ih (sq_nonneg _)) (by positivity)

omit [AddCommGroup H] [AddCommGroup G] in
theorem error_nonneg (f : H × G → ℂ) (g : H → ℂ) : 0 ≤ error f g :=
  expect_nonneg fun _ _ => norm_nonneg _

private theorem translate (u : H → ℝ) (a : H) :
    (𝔼 x, u (x+a)) = 𝔼 x, u x :=
  Fintype.expect_equiv (Equiv.addRight a) _ u fun _ => rfl

private theorem translate' (u : H → ℝ) (a : H) :
    (𝔼 x, u (a+x)) = 𝔼 x, u x :=
  Fintype.expect_equiv (Equiv.addLeft a) _ u fun _ => rfl

omit [Fintype H] in
private theorem derivative_bound {u : H → ℂ} (hu : ∀ x, ‖u x‖ ≤ B)
    (a x : H) : ‖multiplicativeDerivative u a x‖ ≤ B^2 := by
  rw [multiplicativeDerivative,norm_mul,norm_star,sq]
  exact mul_le_mul (hu _) (hu _) (norm_nonneg _) ((norm_nonneg _).trans (hu x))

omit [Fintype H] in
private theorem derivative_variation (hf : ∀ x, ‖f x‖ ≤ B) (hg : ∀ x, ‖g x‖ ≤ B)
    (hv : ∀ x, (𝔼 y, ‖f (x,y) - g x‖) ≤ δ) (a : H × G) (x : H) :
    (𝔼 y, ‖multiplicativeDerivative f a (x,y) - multiplicativeDerivative g a.1 x‖)
      ≤ 2*B*δ := by
  have hB := (norm_nonneg _).trans (hg x)
  let u (x : H) (y : G) := ‖f (x,y) - g x‖
  calc
    _ ≤ 𝔼 y, (u x y * B + B * u (x+a.1) (y+a.2)) := by
      apply expect_le_expect
      intro y _
      let z := (x+a.1,y+a.2)
      change ‖f (x,y) * star (f z) - g x * star (g (x+a.1))‖ ≤ _
      apply (norm_sub_le_norm_sub_add_norm_sub _ (g x * star (f z)) _).trans
      rw [← sub_mul,← mul_sub,← star_sub,norm_mul,norm_mul,norm_star,norm_star]
      exact add_le_add (mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _))
    _ ≤ δ * B + B * δ := by
      rw [expect_add_distrib,← expect_mul,← mul_expect,translate (u (x+a.1))]
      exact add_le_add (mul_le_mul_of_nonneg_right (hv x) hB)
        (mul_le_mul_of_nonneg_left (hv _) hB)
    _ = _ := by ring

/-- Averaging the shift makes the two fibre arguments independent. -/
private theorem cross_error (u v : G → ℂ) (a b : ℂ)
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B)
    (hu : (𝔼 y, ‖u y - a‖) ≤ δ) (hv : (𝔼 y, ‖v y - b‖) ≤ δ) :
    (𝔼 t, ‖(𝔼 y, u y * star (v (y+t))) - a * star b‖) ≤
      δ^2 + ‖(𝔼 y, u y) - a‖ * B + B * ‖(𝔼 y, v y) - b‖ := by
  let r (t y : G) := (u y - a) * star (v (y+t) - b)
  have id (t : G) : (𝔼 y, u y * star (v (y+t))) - a * star b =
      (𝔼 y, r t y) + ((𝔼 y, u y) - a) * star b + a * star ((𝔼 y, v y) - b) := by
    have e : (𝔼 y, v (y+t)) = 𝔼 y, v y :=
      Fintype.expect_equiv (Equiv.addRight t) _ v fun _ => rfl
    simp only [r, star_sub, mul_sub, sub_mul,
      expect_sub_distrib, ← expect_mul, ← mul_expect, expect_star, Fintype.expect_const, e]
    ring
  calc
    _ ≤ 𝔼 t, ((𝔼 y, ‖u y-a‖ * ‖v (y+t)-b‖) +
         ‖(𝔼 y, u y) - a‖ * B + B * ‖(𝔼 y, v y) - b‖) := by
      apply expect_le_expect
      intro t _
      rw [id]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · simpa only [r,norm_mul,norm_star] using
          (RCLike.norm_expect_le (K:=ℂ) (s:=univ) (f:=r t))
      · rw [norm_mul,norm_star]
        exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      · rw [norm_mul,norm_star]
        exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ ≤ _ := by
      rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const,
        expect_comm]
      refine add_le_add (add_le_add ?_ le_rfl) le_rfl
      simp_rw [← mul_expect,translate' (fun z => ‖v z-b‖)]
      rw [← expect_mul,sq]
      exact mul_le_mul hu hv (expect_nonneg fun _ _ => norm_nonneg _)
        ((expect_nonneg fun _ _ => norm_nonneg _).trans hu)

private theorem derivative_error (hg : ∀ x, ‖g x‖ ≤ B)
    (hv : ∀ x, (𝔼 y, ‖f (x,y) - g x‖) ≤ δ) :
    (𝔼 a : H × G, error (multiplicativeDerivative f a) (multiplicativeDerivative g a.1)) ≤
      δ^2 + 2*B*error f g := by
  let d (x : H) := ‖(𝔼 y, f (x,y)) - g x‖
  rw [← univ_product_univ,expect_product]
  refine expect_le univ_nonempty fun h _ => ?_
  unfold error
  rw [expect_comm]
  calc
    _ ≤ 𝔼 x : H, (δ^2 + d x * B + B * d (x+h)) := by
      refine expect_le_expect fun x _ => ?_
      exact cross_error (fun y => f (x,y)) (fun y => f (x+h,y)) (g x) (g (x+h))
        (hg _) (hg _) (hv _) (hv _)
    _ = _ := by
      rw [expect_add_distrib,expect_add_distrib,← expect_mul,← mul_expect,
        Fintype.expect_const,translate d]
      change δ^2 + (𝔼 x, d x) * B + B * (𝔼 x, d x) = δ^2 + 2*B*(𝔼 x, d x)
      ring

theorem average (n : ℕ) (hf : ∀ x, ‖f x‖ ≤ B) (hg : ∀ x, ‖g x‖ ≤ B)
    (hv : ∀ x, (𝔼 y, ‖f (x,y) - g x‖) ≤ δ) :
    ‖gowersMoment n f - gowersMoment n g‖ ≤
      cost n B * (δ^2 + error f g) := by
  have hB := (norm_nonneg _).trans (hg 0)
  induction n generalizing B δ f g with
  | zero =>
    rw [gowersMoment,gowersMoment,cost,one_mul,← univ_product_univ,expect_product,
      ← expect_sub_distrib]
    exact (RCLike.norm_expect_le (K:=ℂ)).trans (le_add_of_nonneg_left (sq_nonneg _))
  | succ n ih =>
    have e : gowersMoment (n+1) g =
        𝔼 a : H × G, gowersMoment n (multiplicativeDerivative g a.1) := by
      rw [gowersMoment,← univ_product_univ,expect_product]
      simp only [Fintype.expect_const]
    rw [e,gowersMoment,← expect_sub_distrib]
    apply (RCLike.norm_expect_le (K:=ℂ)).trans
    refine (expect_le_expect fun a _ => ih (derivative_bound hf a) (derivative_bound hg a.1)
      (derivative_variation hf hg hv a) (sq_nonneg _)).trans ?_
    rw [← mul_expect,expect_add_distrib,Fintype.expect_const,cost,mul_assoc (cost n (B^2))]
    refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl (derivative_error hg hv)).trans ?_)
      (cost_nonneg n (sq_nonneg _))
    nlinarith only [mul_nonneg (sq_nonneg (2*B)) (error_nonneg f g),
      mul_nonneg hB (sq_nonneg δ), error_nonneg f g]

theorem average_exact (n : ℕ) (hf : ∀ x, ‖f x‖ ≤ B)
    (h : ∀ x, (𝔼 y, f (x,y)) = g x)
    (hv : ∀ x, (𝔼 y, ‖f (x,y) - g x‖) ≤ δ) :
    ‖gowersMoment n f - gowersMoment n g‖ ≤ cost n B * δ^2 := by
  have hg (x) : ‖g x‖ ≤ B := by
    rw [← h x]
    exact (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty fun _ _ => hf _)
  simpa only [error,h,sub_self,norm_zero,expect_const_zero,add_zero] using
    average n hf hg hv

theorem moment_equiv (n : ℕ) (e : H ≃+ G) (u : H → ℂ) (v : G → ℂ)
    (he : ∀ x, u x = v (e x)) : gowersMoment n u = gowersMoment n v := by
  induction n generalizing u v with
  | zero => exact Fintype.expect_equiv e.toEquiv _ _ he
  | succ n ih =>
    rw [gowersMoment,gowersMoment]
    refine Fintype.expect_equiv e.toEquiv _ _ fun h => ih _ _ fun x => ?_
    simp only [multiplicativeDerivative,he,map_add]
    rfl

end
end AffineElliott.Fibre
end
