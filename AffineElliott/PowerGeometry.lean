module

public import AffineElliott.LinearCut
public import AffineElliott.PowerGraph
public import Chowla.PrimeTwist.SceneObstruction

/-! # Application of the polynomial geometry estimate to power-size data -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Lift Chowla.Terminal Chowla.Levels Chowla.MarkedGraph
open Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Ladder (R)
variable {a b B C κ τ : ℝ} {j : ℕ}

def PowerGeometry (D : Scene) (r A : ℕ) (p q : ℝ) : Prop :=
  ∀ {α : Type} {ι : Type} [Fintype ι] [Fintype α]
    {E : Edges α} {z : α → ℕ} {f : α → Word} {M : Bracket ι} {b₀ : ℕ}
    {v : α → ℕ → ι → ℝ} {w : α → ℕ → ℝ},
    Fintype.card ι = r →
    Graph E z f D.U D.X D.h D.Q (1 / exp p) →
    0 < b₀ → (b₀:ℝ) ≤ exp p → M.Bounded (exp p) →
    Poly.Raw M A b₀ E (fun i => position D.h (z i)) v w D.Q (100*(D.h:ℝ)) (exp p) →
    ∃ (S : Finset α) (a : ℕ) (m : ι → ℤ), D.Y ≤ exp q * S.card ∧
      0 < a ∧ (a:ℝ) ≤ exp q ∧ m ≠ 0 ∧
      (∀ t, |(m t : ℝ)| ≤ exp q) ∧
      ∀ i ∈ S, ∃ P : ℕ → ℤ, ∀ t : ℝ, |t - z i| ≤ 100*(D.h:ℝ) →
        |(a:ℝ) * (∑ q, (m q : ℝ) * vectorEval A (v i) t q) - rightEval A P t| ≤
          exp q

theorem graph_geometry (hb : 1000000 ≤ b) (hτ : 0 < τ)
    (r A : ℕ) (hg : Frequent.{0,0} r A) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ α : ℝ, 0 < α → α ≤ κ →
    ∀ᶠ D in scenes a b B C j, PowerGeometry D r A (α*R D.x) (τ*R D.x) := by
  have hb' : 0 < b := by linarith
  obtain ⟨L,c,hL,hc,hg⟩ := hg
  have hlog := logY_power_Q (a := a) (B := B) (C := C) (j := j) 1000000
    (by simpa using hb : ((1000000:ℕ):ℝ) ≤ b)
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  refine ⟨min c (τ/(L:ℝ)),lt_min hc (div_pos hτ hL'),?_⟩
  intro α hα ha
  have ha' := ha.trans (min_le_left ..)
  have haL := (le_div_iff₀' (by exact_mod_cast hL : (0:ℝ)<L)).mp (ha.trans (min_le_right ..))
  filter_upwards [(Y_tendsto hb').eventually hg,hlog,Q_power 3,height_power 2,
    window,(Q_tendsto hb').eventually_ge_atTop 100,
    ((power_large hα).comp large_x).eventually_ge_atTop 2] with D hg hlog hq hy hw hQ ht₂
  have hR := zero_le_one.trans hw.1.scale
  have hU := count_outer hw.1 hb
  have ht : exp (α*R D.x) ≤ (D.U.card:ℝ)^c := by
    apply le_trans _ (Real.rpow_le_rpow (exp_pos _).le hU hc.le)
    rw [← Real.exp_mul,exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonneg_left ha' hR
  have hpay : (exp (α*R D.x))^L ≤ exp (τ*R D.x) := by
    rw [← exp_natCast_mul,exp_le_exp,←mul_assoc]
    exact mul_le_mul_of_nonneg_right haL hR
  change 2 ≤ exp (α*R D.x) at ht₂
  intro I ι _ _ E z f M b₀ v w hr hgraph hb₀ hbound hM he
  have hh : 100 ≤ (D.h:ℝ) := hQ.trans hw.1.Qh
  have hh₀ : 0 < (D.h:ℝ) := Nat.cast_pos.mpr hw.1.h_pos
  have hh₁ : (D.Q:ℝ)^20 ≤ 100*(D.h:ℝ) := hw.1.long.trans (by linarith)
  have hh₂ : 100*(D.h:ℝ) ≤ D.Y :=
    (mul_le_mul_of_nonneg_right hh hh₀.le).trans (by simpa only [sq] using hy)
  have hmass : D.Y * (D.U.card:ℝ)^2 ≤ exp (α*R D.x) * countEdges E univ univ := by
    have hi := hgraph.dense
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (exp_pos _), mul_comm _ (exp _)] at hi
    exact hi
  have hp := hgraph.positions
  have hn : 0 < (D.U.card:ℝ) := (exp_pos _).trans_le hU
  let _ := nonempty_positions hp hn hmass
  rw [D.dyadic] at hp ht hmass
  obtain ⟨S,a,m,hS,ha,ha',_,hm,hm',hE⟩ :=
    hg D.Q hlog hq hr hp hgraph.balanced ht₂ ht hh₁ hh₂ hmass hb₀ hbound hM he
  refine ⟨S,a,m,hS.trans (mul_le_mul_of_nonneg_right hpay (Nat.cast_nonneg _)),
    ha,ha'.trans hpay,hm,fun t => (hm' t).trans hpay,?_⟩
  intro i hi
  obtain ⟨P,hP⟩ := hE i hi
  refine ⟨P,fun t ht => (hP t ?_).trans hpay⟩
  rwa [position, mul_div_cancel₀ _ (by positivity)]

end LastBlock

end
end AffineElliott
end
