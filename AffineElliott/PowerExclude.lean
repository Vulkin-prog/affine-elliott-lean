module

public import AffineElliott.PowerFit

/-! # The obstruction for polynomial phases with a power-sized period -/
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
variable {β : ℝ}

theorem small_exponent (ha : 0 < a) (hγ : 0 < γ) (s K L : ℕ) :
    ∃ η : ℝ, 0 < η ∧ 16*η ≤ 1 ∧ charge 0*η ≤ a ∧ charge s*η ≤ a ∧
      16*(degreeCost K L:ℝ)*η ≤ γ := by
  have h₀ := charge_pos 0
  have hs := charge_pos s
  have hd : (0:ℝ) < 16*(degreeCost K L:ℝ) := by unfold degreeCost; positivity
  let η := min (min (1/16) (a/charge 0)) (min (a/charge s) (γ/(16*degreeCost K L)))
  refine ⟨η,by unfold η; positivity,?_⟩
  have hh : η ≤ 1/16 ∧ η ≤ a/charge 0 ∧ η ≤ a/charge s ∧ η ≤ γ/(16*degreeCost K L) := by
    rw [← and_assoc,← le_min_iff,← le_min_iff,← le_min_iff]
  have h := (le_div_iff₀ h₀).mp hh.2.1
  have w := (le_div_iff₀ hs).mp hh.2.2.1
  have u := (le_div_iff₀ hd).mp hh.2.2.2
  exact ⟨by linarith [hh.1],by linarith,by linarith,by linarith⟩

theorem power_le_period (w : D.Window a b B C) (hβ : 0 < β) (hγ : γ ≤ β*a) :
    power D.x γ ≤ (D.P:ℝ)^β := by
  have hp : (0:ℝ) < D.P := by exact_mod_cast (show 0 < D.P by have := w.posP; omega)
  rw [power,rpow_def_of_pos hp,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hγ (zero_le_one.trans w.scale),
    mul_le_mul_of_nonneg_left w.lowerP hβ.le]

theorem exclude_phase (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hβ : 0 < β) (j s : ℕ) :
    ∃ η : ℝ, 0 < η ∧ charge 0*η ≤ a ∧
    ∀ᶠ D in scenes a b B C j, let T := power D.x η;
      Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β) →
      ¬ D.Many (T^3) (PolynomialClass (s+1) D.h (T^16)) := by
  obtain ⟨A,L,t,hA,ht,hcomp⟩ := Chowla.Lift.Poly.lipschitz.{0} hGRH (s+1) 1
  obtain ⟨K,_,hselect⟩ := Abelian.common.{0} (s+1)
  let γ := min 1 (min t (β*a))
  have hγ : 0 < γ := by unfold γ;positivity
  have h₁ : γ ≤ t := le_trans (min_le_right ..) (min_le_left ..)
  have h₂' : γ ≤ β*a := le_trans (min_le_right ..) (min_le_right ..)
  obtain ⟨η,hη,hη',hc₀,hcs,he⟩ := small_exponent ha hγ s K L
  refine ⟨η,hη,hc₀,?_⟩
  have hroom := fit (a:=a) (B:=B) (C:=C) (j:=j) hb hA hη (min_le_left ..) h₁ he (s+1)
  filter_upwards [hroom,polynomial_graph ha hb hB hC j hη hη' hcs,
    logY_power_Q 1000000 (by simpa using hb),Q_power 3,
    (Y_tendsto (by linarith : 0 < b)).eventually hcomp,
    window,large_x.eventually_ge_atTop 4,((power_large hη).comp large_x).eventually_ge_atTop 1]
    with D H hg hlog hq hc hw hx hp
  dsimp only at H hg ⊢
  intro hsharp hmany
  have har := hsharp.blocks (k:=s+1+2) (power_pos D.x γ)
    (power_le_period hw.1 hβ h₂') hx H.scale
  let T := (power D.x η)^16
  let W := T^K
  have h₂ : (power D.x η)^3 ≤ T := pow_le_pow_right₀ hp (by decide)
  obtain ⟨V,f,E,hf,hv,hcnt,he⟩ := hg hmany
  have : Nonempty V := by
    have hc' : 0 < V.card := by
      by_contra! hm
      rw [Nat.eq_zero_of_le_zero hm,Nat.cast_zero,mul_zero] at hcnt
      exact H.scale.ypos.not_ge hcnt
    exact (card_pos.mp hc').to_subtype
  choose P hP using fun i => (hf i).1
  obtain ⟨F,b₀,hpos,hbal,hden,hb₀,hb₀',hco⟩ :=
    hselect H.scale H.two H.enough he hP
  have hb₀'' : (b₀:ℝ) ≤ 1/(1/W)^1 := by
    rw [pow_one,one_div,one_div,inv_inv]
    exact hb₀'
  have hden' := H.density
  have hpr := hpos
  rw [D.dyadic] at hpr hden hden'
  have hsmall : 1/W ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ H.one
  have hsync := hc D.Q hlog hq (f := P) (h := (100*D.h:ℝ)) (δ := 1/W) (E₀ := W)
    (b₀ := b₀) hpr hbal H.one H.long hden' hsmall hden hb₀ hb₀''
    (fun i => (hP i).degree) hco
  rw [← D.dyadic] at hsync
  exact synchronized (power_pos D.x γ) H.scale har H.card hv hP
    (fun i => (hf i).2.mono h₂) hpos (by linarith [H.two]) H.loss H.one
    H.freq H.saving hsync

end LastBlock

end
end AffineElliott
end
