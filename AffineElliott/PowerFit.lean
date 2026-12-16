module

public import AffineElliott.PowerBlocks
public import Chowla.Abelian.Assembly
public import Chowla.Lift.Lipschitz

/-! # Leaving room for the scalar synchronization at a fixed power -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Ladder Chowla.MarkedArithmetic Chowla.MarkedGraph
open Chowla.Levels (Word)
variable {D : Scene} {a b B C η : ℝ} {j i d s n : ℕ} {P U H N L : ℝ}
open Chowla.Abelian (price price_large price_bound)
open Chowla.Lift.Poly (LipschitzTheorem)
open ErdosGRH
variable {A t γ : ℝ} {K L' k : ℕ}

structure Fit (D : Scene) (k : ℕ) (T R M t J : ℝ) : Prop where
  two : 2 ≤ T
  one : 1 ≤ R
  loss : 1 ≤ M
  card : 0 < D.U.card
  density : (D.U.card:ℝ)^(-t) ≤ 1/R
  scale : Scale D.X D.h D.Q
  enough : R ≤ width D.h D.Q
  long : (D.Q:ℝ)^5 * R ≤ 100 * D.h
  freq : 8*(M*R*D.Y^(k+1)) ≤ (D.X:ℝ)^(k+2)
  saving : 100*T*M*(1+8*(M*R)) < J

def degreeCost (K L : ℕ) := 2+2*(1+K*L)+K

theorem scale_pow {x : ℝ} {l : ℕ} (hr : 0 ≤ R x)
    (h : 16*l*η ≤ γ) : ((power x η)^16)^l ≤ power x γ := by
  unfold power
  rw [← pow_mul,← exp_natCast_mul,exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h hr]

theorem fit (hb : 1000000 ≤ b) (ha : 1 ≤ A) (hη : 0 < η)
    (hγ : γ ≤ 1) (ht : γ ≤ t) (hcost : 16*(degreeCost K L':ℝ)*η ≤ γ) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, let T := (power D.x η)^16;
      Fit D k T (T^K) (price A (T^K) L') t (power D.x γ) := by
  filter_upwards [scene_scale,window,((power_large hη).comp large_x).eventually_gt_atTop 900,
    ((power_large hη).comp large_x).eventually_ge_atTop A] with D hs hw hT₁ hT₂
  let T := (power D.x η)^16
  let W := T^K
  let M := price A W L'
  have hR := zero_le_one.trans hw.1.scale
  change 900 < power D.x η at hT₁
  have hpow : power D.x η ≤ T := le_self_pow₀ (by linarith) (by decide : 16 ≠ 0)
  have hT' := hT₁.trans_le hpow
  have hT : 2 ≤ T := by linarith
  have hp : 1 ≤ T := by linarith
  have hr : 1 ≤ W := one_le_pow₀ hp
  have hM : 1 ≤ M := price_large ha hr
  have hc := count_outer hw.1 hb
  have hu : 0 < D.U.card := Nat.cast_pos.mp ((exp_pos _).trans_le hc)
  have hq : power D.x γ ≤ (D.Q:ℝ) := by
    apply (exp_le_exp.mpr _).trans ((exp_le_exp.mpr hw.1.lowerQ).trans_eq (exp_log hw.1.Q_pos))
    exact mul_le_mul_of_nonneg_right (by linarith) hR
  have hsav := scale_pow hR hcost
  have hW : W ≤ power D.x γ :=
    (pow_le_pow_right₀ hp (by unfold degreeCost;omega : K ≤ degreeCost K L')).trans hsav
  have ht' : 0 ≤ t := by
    have h : 0 ≤ 16*(degreeCost K L':ℝ)*η := by positivity
    exact (h.trans hcost).trans ht
  have he : (D.U.card:ℝ)^(-t) ≤ 1/W := by
    rw [Real.rpow_neg (by positivity),one_div]
    apply inv_anti₀ (zero_lt_one.trans_le hr)
    apply hW.trans
    apply le_trans _ (Real.rpow_le_rpow (exp_pos _).le hc ht')
    rw [power,← exp_mul,exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_left ht hR
  have hh : (D.Q:ℝ)^5 * W ≤ D.h := by
    apply (mul_le_mul_of_nonneg_left (hW.trans hq) (by positivity : 0 ≤ (D.Q:ℝ)^5)).trans
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hs.one (by decide)).trans hw.1.long
  have hw' : W ≤ width D.h D.Q := by
    rw [MarkedGraph.width,le_div_iff₀ hs.qpos,mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hs.one (by decide : 5 ≠ 0))
      (zero_le_one.trans hr)).trans hh
  have hsmall : 100*T*M*(1+8*(M*W)) < power D.x γ :=
    (price_bound hT' ha (le_trans hT₂ hpow) K L').trans_le hsav
  refine ⟨hT,hr,hM,hu,he,hs,hw',hh.trans ?_,?_,hsmall⟩
  · linarith [Nat.cast_nonneg (α:=ℝ) D.h]
  · have hm : 8*(M*W) ≤ (D.X:ℝ) := by
      have hm₁ : 1 ≤ 100*T*M := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hp) hM
      have hm₂ : 8*(M*W) ≤ 100*T*M*(1+8*(M*W)) := by
        exact (le_add_of_nonneg_left zero_le_one).trans
          (le_mul_of_one_le_left (by positivity) hm₁)
      exact hm₂.trans ((hsmall.le.trans hq).trans hs.qx)
    have hx : 1 ≤ (D.X:ℝ) := by exact_mod_cast hs.xpos
    have hy : D.Y ≤ (D.X:ℝ) :=
      div_le_self (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le (by norm_num)
        (by exact_mod_cast hs.pos : (1:ℝ) ≤ D.h))
    have hy' : 0 < D.Y := hs.ypos
    rw [← mul_assoc]
    refine (mul_le_mul hm (pow_le_pow_left₀ hy'.le hy (k+1)) (by positivity)
      (Nat.cast_nonneg _)).trans ?_
    rw [← pow_succ']

end LastBlock

end
end AffineElliott
end
