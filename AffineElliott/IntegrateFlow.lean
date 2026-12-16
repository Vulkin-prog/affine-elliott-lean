module

public import AffineElliott.WeakCalculus

/-! # Integration of a constant left logarithmic derivative -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 Module LieModule
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable [LieAlgebra ℝ L] {ι : Type*} [Fintype ι] (e : Basis ι ℝ L)

omit [LieAlgebra ℝ L] in
theorem jet_variation (hn : lowerCentralSeries ℚ L L s = ⊥)
    {x y z : L} (h : variation s x z = y) :
    jet x z = lieBCH s (jet x 0) (jet 0 y) := by
  rw [←h,← variation_eq hn,←lieBCH_assoc (dualLie_lowerCentralSeries_eq_bot hn)]
  have h₁ : lieBCH s (jet x 0) (jet (-x) 0) = 0 := by
    simpa only [jet_neg,neg_zero,neg_neg] using
      lieBCH_neg_left (dualLie_lowerCentralSeries_eq_bot hn) (jet (-x) 0)
  rw [h₁,lieBCH_zero_left (dualLie_lowerCentralSeries_eq_bot hn)]

theorem jet_cancel (hn : lowerCentralSeries ℚ L L s = ⊥)
    {x y z : L} (h : variation s x z = y) (a : ℝ) :
    lieBCH s (jet x z) (jet (a • y) (-y)) = jet (lieBCH s x (a • y)) 0 := by
  have hn' := dualLie_lowerCentralSeries_eq_bot hn
  have hc : ⁅jet (0:L) y,jet (a • y) (-y)⁆ = 0 := by
    rw [jet_lie,zero_lie,zero_lie,lie_smul,lie_self,smul_zero,zero_add,jet_zero]
  rw [jet_variation hn h,lieBCH_assoc hn',lieBCH_eq_add_of_lie_eq_zero hn' hc,
    jet_add,add_neg_cancel,zero_add]
  simp only [jet,map_zero,add_zero,map_lieBCH]

omit [LieAlgebra ℚ L] [Fintype ι] in
theorem const_component {f : ℝ → L} (h : ∀ t, Weak (fun a => f (t+a)) 0)
    (t : ℝ) (i : ι) : e.repr (f t) i = e.repr (f 0) i := by
  have hh (v : ℝ) : HasDerivAt (fun u => e.repr (f u) i) 0 v := by
    have hv := h v (e.coord i)
    rw [map_zero] at hv
    exact translated hv
  exact is_const_of_deriv_eq_zero (fun z => (hh z).differentiableAt)
    (fun z => (hh z).deriv) t 0

include e in
theorem integrate_left (hn : lowerCentralSeries ℚ L L s = ⊥)
    (f g : ℝ → L) (x y : L) (hx : f 0 = x)
    (hd : ∀ t, Weak (fun a => f (t+a)) (g t))
    (he : ∀ t, variation s (f t) (g t) = y) (t : ℝ) :
    f t = lieBCH s x (t • y) := by
  let p (t : ℝ) := lieBCH s (f t) (t • (-y))
  have hv (u : ℝ) : Weak (fun a => p (u+a)) 0 := by
    have hneg : Weak (fun a : ℝ => (u+a) • (-y)) (-y) := by
      intro φ
      simp only [map_smul,smul_eq_mul]
      simpa using ((hasDerivAt_id' (0:ℝ)).const_add u).mul_const (φ (-y))
    have h := (rules e).bch s (f:=fun a => f (u+a)) (g:=fun a => (u+a) • (-y)) (hd u) hneg
    simp only [add_zero,smul_neg,←neg_smul,jet_cancel hn (he u),tangent_jet] at h
    simp only [p,smul_neg,←neg_smul]
    exact h
  have h₀ : p 0 = x := by
    unfold p
    rw [hx,zero_smul,lieBCH_eq_add_of_lie_eq_zero hn (lie_zero _),add_zero]
  have hp : p t = x := (e.repr.injective (Finsupp.ext (const_component e hv t))).trans h₀
  rw [← hp]
  unfold p
  rw [lieBCH_assoc hn,smul_neg,lieBCH_neg_left hn,
    lieBCH_eq_add_of_lie_eq_zero hn (lie_zero _),add_zero]

end BCHCoordinates

end
end AffineElliott
end
