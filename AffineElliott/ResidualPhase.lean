module

public import AffineElliott.CubeFactor
public import AffineElliott.PolyCut

/-! # Polynomial subtraction with a Lipschitz estimate for the remainder -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Polynomial
variable {d : ℕ} {a m L : ℝ}

theorem polynomial_primitive {p : Polynomial ℝ} (hp : p.natDegree ≤ d) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d+1 ∧ derivative q = p := by
  refine ⟨∑ i ∈ range (d+1), C (p.coeff i / ((i+1:ℕ):ℝ)) * X^(i+1),?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact mem_range.mp hi
  rw [map_sum]
  refine Eq.trans ?_ (p.as_sum_range_C_mul_X_pow' (show p.natDegree < d+1 by omega)).symm
  refine sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow,div_mul_cancel₀ _ (by positivity),Nat.add_sub_cancel]

def RestrictedVariation (a m L : ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ Set.Icc a (a+m), ∀ y ∈ Set.Icc a (a+m), |f x - f y| ≤ L * |x-y|

theorem variation_of_derivative {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a (a+m), HasDerivAt f (g x) x)
    (hb : ∀ x ∈ Set.Icc a (a+m), |g x| ≤ L) : RestrictedVariation a m L f := by
  intro x hx y hy
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (h z hz).hasDerivWithinAt) hb hy hx

/-- Start with a derivative bound of order d+1 on the whole block.
Integrate one polynomial at a time, keeping the residual zero at a. -/
theorem polynomial_remainder (hm : 0 ≤ m) (hL : 0 ≤ L) (d : ℕ)
    (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a (a+m), HasDerivAt f (g 0 x) x)
    (h' : ∀ i x, x ∈ Set.Icc a (a+m) → HasDerivAt (g i) (g (i+1) x) x)
    (hb : ∀ x ∈ Set.Icc a (a+m), |g d x| ≤ L) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ p.eval a = f a ∧
      RestrictedVariation a m (L * m^d) (fun x => f x - p.eval x) := by
  induction d generalizing f g with
  | zero =>
    refine ⟨C (f a),by simp,by simp,?_⟩
    intro x hx y hy
    simpa using variation_of_derivative h hb x hx y hy
  | succ d ih =>
    obtain ⟨p,hp,he,hp'⟩ := ih (g 0) (fun i => g (i+1)) (h' 0) (fun i => h' _) hb
    obtain ⟨q,hq,hq'⟩ := polynomial_primitive hp
    let r := q + C (f a - q.eval a)
    have hr : derivative r = p := by simp [r,hq']
    refine ⟨r,(natDegree_add_le _ _).trans (max_le hq (by simp)),by simp [r],?_⟩
    apply variation_of_derivative (g:=fun x => g 0 x - p.eval x)
    · intro x hx
      have hd := r.hasDerivAt x
      rw [hr] at hd
      exact (h x hx).sub hd
    intro x hx
    have hw := hp' x hx a ⟨le_rfl,le_add_of_nonneg_right hm⟩
    dsimp only at hw
    rw [he,sub_self,sub_zero,abs_of_nonneg (sub_nonneg.mpr hx.1)] at hw
    rw [pow_succ,← mul_assoc]
    exact hw.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity))

def turnScale (p : Polynomial ℝ) := C (1/(2*Real.pi)) * p

theorem turnScale_degree (p : Polynomial ℝ) : (turnScale p).natDegree ≤ p.natDegree :=
  natDegree_C_mul_le _ _

theorem turnScale_eval (p : Polynomial ℝ) (x : ℝ) :
    turn ((turnScale p).eval x) = Complex.exp (↑(p.eval x) * Complex.I) := by
  simp only [turnScale,eval_mul,eval_C,turn]
  congr 1
  push_cast
  have h : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem remove_polynomial (φ : ℝ → ℝ) (p : Polynomial ℝ) (x : ℝ) :
    wave φ x * turn ((-turnScale p).eval x) =
    wave (fun y => φ y - p.eval y) x := by
  rw [eval_neg,turn_neg,turnScale_eval,wave,wave,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add,Complex.ofReal_sub]
  ring_nf

def affinePoly (a m : ℝ) := C a + C m * X

theorem affinePoly_degree (a m : ℝ) : (affinePoly a m).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp)))

theorem comp_affine_degree {p : Polynomial ℝ} (hp : p.natDegree ≤ d) (a m : ℝ) :
    (p.comp (affinePoly a m)).natDegree ≤ d :=
  natDegree_comp_le.trans ((Nat.mul_le_mul hp (affinePoly_degree _ _)).trans (Nat.mul_one _).le)

@[simp] theorem affinePoly_eval (a m x : ℝ) : (affinePoly a m).eval x = a+m*x := by
  simp [affinePoly]

theorem turn_continuous : Continuous turn := by unfold turn;fun_prop

def unitPhase (φ : ℝ → ℝ) (a m : ℝ) (u : ℝ) := wave φ (a+m*u)

theorem unitPhase_bound {φ : ℝ → ℝ} (hf : Measurable φ) (a m : ℝ) :
    UnitAmplitude (unitPhase φ a m) := by
  refine ⟨?_,fun u _ => (wave_norm _ _).le⟩
  unfold unitPhase wave
  fun_prop

theorem unitPhase_cont {φ : ℝ → ℝ} (hm : 0 ≤ m)
    (hc : ContinuousOn φ (Set.Icc a (a+m))) : ContinuousOn (unitPhase φ a m) (Set.Icc 0 1) := by
  have h : ContinuousOn (fun u => φ (a+m*u)) (Set.Icc 0 1) := by
    apply hc.comp (f:=fun u => a+m*u) (by fun_prop)
    intro x hx
    exact ⟨le_add_of_nonneg_right (mul_nonneg hm hx.1),
      add_le_add_right (mul_le_of_le_one_right hm hx.2) _⟩
  exact Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn h).mul continuousOn_const)

theorem UnitAmplitude.twist {F : ℝ → ℂ} (h : UnitAmplitude F) (p : Polynomial ℝ) :
    UnitAmplitude (fun u => F u * turn (p.eval u)) := by
  refine ⟨h.1.mul (turn_continuous.measurable.comp p.continuous.measurable),?_⟩
  intro x hx
  rw [norm_mul,turn_norm,mul_one]
  exact h.2 x hx

theorem realCube_poly {f : ℝ → ℂ} (hf : UnitAmplitude f)
    (hc : ContinuousOn f (Set.Icc 0 1)) {p : Polynomial ℝ} (hp : p.natDegree ≤ d) :
    realCubeMoment (d+1) (fun u => f u * turn (p.eval u)) = realCubeMoment (d+1) f := by
  let V := fun m j : ℕ => f (j/(m:ℝ))
  let q := fun m : ℕ => p.comp (affinePoly 0 (m:ℝ)⁻¹)
  have ht := real_grid_constant (V:=V) (a:=fun _ => 0) tendsto_id hf hc
    (Eventually.of_forall fun i j _ => by simp [V]) d
  have hu := real_grid_constant (V:=fun i => polyTwist (V i) (q i)) (a:=fun _ => 0)
    tendsto_id (hf.twist p) (hc.mul ((turn_continuous.comp p.continuous).continuousOn))
    (Eventually.of_forall fun i j _ => by
      simp [polyTwist,q,V,eval_comp,div_eq_inv_mul]) d
  have hq (i) : (q i).natDegree ≤ d := comp_affine_degree hp _ _
  simp only [blockGowers_poly (hq _)] at hu
  exact tendsto_nhds_unique hu ht

end
end AffineElliott
end
