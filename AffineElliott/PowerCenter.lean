module

public import AffineElliott.CommonMode

/-! # The central dichotomy with logarithmic cost linear in the input -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.Terminal Chowla.Vertical Chowla.LocalLift
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module
open scoped TensorProduct BigOperators NNReal
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

open FH

def splitLoss (d : ℕ) : ℝ := 14 * modeLoss d * (kernelDegree (d*d) 2:ℝ)

theorem splitLoss_one (d : ℕ) : 1 ≤ splitLoss d := by
  have h : 1 ≤ (kernelDegree (d*d) 2 : ℝ) := by
    exact_mod_cast (show 1 ≤ kernelDegree (d*d) 2 by unfold kernelDegree; omega)
  exact one_le_mul_of_one_le_of_one_le (by linarith [modeLoss_le d,Nat.cast_nonneg (α:=ℝ) d]) h

theorem fixed_split {D : Scene} (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 3 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hdim : 0 < d)
    (hq : splitLoss d * p ≤ q) :
    (∃ v : G.L, v ≠ 0 ∧ (∀ w : G.L, ⁅v,w⁆ = 0) ∧
      (∀ i, rationalLogHeight (G.model.basis.repr v i) ≤ q) ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G v t)) ∨
    (finrank ℚ (LieAlgebra.center ℚ G.L) = 1 ∧
      D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ CenterMode G t)) := by
  classical
  let a := (kernelDegree (d*d) 2:ℝ)*p
  let b := modeLoss d*a
  have hp₀ : 0 ≤ p := by linarith
  have hpa : p ≤ a := le_mul_of_one_le_left hp₀ (by
    exact_mod_cast (show 1 ≤ kernelDegree (d*d) 2 by unfold kernelDegree; omega))
  have ha := hp.trans hpa
  have ha₀ := hp₀.trans hpa
  have hmode := mul_le_mul_of_nonneg_right (modeLoss_le d) ha₀
  have hcost : a + d*a ≤ b := by unfold b;linarith
  have hab : a ≤ b := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) ha₀]
  have hb : 1 ≤ b := by linarith
  have hq' : 14*b ≤ q := by simpa only [b,a,splitLoss,mul_assoc] using hq
  have hbq : b ≤ q := by linarith
  have hGa := GeometryComplexityLE.mono G.model hG hpa
  obtain ⟨r,v,hr,hc,hv,hs,hl⟩ := fixed_basis G.model (by linarith : 1 ≤ p) hG
  have hr₀ : 0 < r := by
    by_contra! h0
    have h0' : r = 0 := by omega
    subst r
    let i : Fin d := ⟨0,hdim⟩
    have hne := G.model.basis.ne_zero i
    obtain ⟨z,hz,_,hz'⟩ := LocalLift.central_in_kernel G.model.filtration
      (0 : G.L →ₗ⁅ℚ⁆ G.L) ⟨G.model.basis i,hne,rfl⟩
    have hmem := hs z hz'
    rw [Set.range_eq_empty v,Submodule.span_empty] at hmem
    exact hz hmem
  obtain ⟨k,hk,hm⟩ := common_mode hd hy (many_mono h hpa) ha hGa hr v hc hv (le_refl b)
  have hchoose (z : G.L) (hz : z ≠ 0) (hz' : ∀ w : G.L, ⁅z,w⁆ = 0)
      (hheight : ∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q)
      (hi : ∀ t : Nil G, Mode G v k t → Invariant G z t) :
      z ≠ 0 ∧ (∀ w : G.L, ⁅z,w⁆ = 0) ∧
        (∀ i, rationalLogHeight (G.model.basis.repr z i) ≤ q) ∧
        D.Many (exp q) (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Invariant G z t) := by
    refine ⟨hz,hz',hheight,(hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
    rintro u f _ ⟨t,ht,ht'⟩
    exact ⟨t,ht.mono hbq,hi t ht'⟩
  by_cases hr' : 2 ≤ r
  · let m i := Central.period G.model (v i)
    have hmb' (i : Fin r) : (m i:ℝ) ≤ exp b := by
      refine (Central.period_bound G.model (v i) hGa (hv i)).trans (exp_le_exp.mpr ?_)
      exact hcost
    obtain ⟨z,hz,hc',hh,c,he,hz'⟩ := fixed_line G.model.basis hb hr' v hc
      (fun i j => (hv i j).trans hab) hl k hk m
      (fun i => Central.period_pos G.model (v i)) hmb'
    exact Or.inl ⟨z,hchoose z hz hc' (fun i => (hh i).trans hq')
      (fun _ ht => ht.invariant_combination hc he hz')⟩
  let i : Fin r := ⟨0,hr₀⟩
  by_cases hk₀ : k i = 0
  · exact Or.inl ⟨v i,hchoose _ (hl.ne_zero i) (hc i)
      (fun j => (hv i j).trans (hab.trans hbq)) (fun _ ht => ht.invariant_of_zero hk₀)⟩
  refine Or.inr ⟨(center_rank (G:=G) v hc hs hl).trans (by omega),
    (hm.mono (exp_le_exp.mpr hbq)).map ?_⟩
  rintro u f _ ⟨t,ht,ht'⟩
  exact ⟨t,ht.mono hbq,(center_rank (G:=G) v hc hs hl).trans (by omega),
    v i,hl.ne_zero i,hc i,k i,hk₀,ht' i⟩

end LastBlock

end
end AffineElliott
end
