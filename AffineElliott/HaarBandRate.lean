module

public import AffineElliott.ArithmeticReading

/-! # Passing the sparse estimates to the actual arithmetic Haar moments -/
open Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
namespace AffineElliott.Fibre
@[expose] public section

variable {k : ℕ}

theorem sampled_periods (d : ℕ) {q : ℕ → ℕ} {u : ℕ → ℕ → ℂ} {v : ℕ → ℂ}
    (hq : ∀ j, 0 < q j) (hu : ∀ j, Weight (q j) (u j)) (hv : ∀ n, ‖v n‖ ≤ 1)
    (hm : ∀ {J N : ℕ → ℕ}, Tendsto J atTop atTop → Tendsto N atTop atTop →
      negligible (fun i => (N i : ℝ))
        (fun i => ∑ n ∈ closedDyad (N i), ‖u (J i) n - v n‖)) :
    ∃ L : ℝ, Tendsto (fun j => residueMoment (d+1) (q j) (u j)) atTop (𝓝 L) ∧
      Tendsto (sampleMoment (d+1) v) atTop (𝓝 L) := by
  refine ⟨_,sample_limits (p:=fun j => sampleMoment (d+1) (u j))
    (fun j => sample_periodic (hq j) (hu j) d) ?_⟩
  intro J N hJ hN
  simp only [dist_eq_norm]
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  apply sample_stable (u:=fun i => u (J i)) (v:=fun _ => v)
    (Eventually.of_forall fun _ => (hu _).2) (Eventually.of_forall fun _ => hv)
  refine sample_of_mass hN (Eventually.of_forall fun i n => ?_) (hm hJ hN) d
  exact (norm_sub_le _ _).trans ((add_le_add ((hu _).2 _) (hv _)).trans_eq (by norm_num))

namespace Split

variable (r : Split k)

def full := arithmeticRow r.a r.b r.z r.s r.c r.w
def small := arithmeticRow r.a r.b r.W r.s r.c r.w
def centred (n : ℕ) := r.full n - r.small n * r.scalar

theorem full_bound (n : ℕ) : ‖r.full n‖ ≤ 1 :=
  arithmeticRow_bound r.weight _ _ _ _ _ n

theorem small_bound (n : ℕ) : ‖r.small n‖ ≤ 1 :=
  arithmeticRow_bound r.weight _ _ _ _ _ n

/-- The total cost is independent of the number of new primes. -/
theorem loss {Y : ℝ} {I : Finset ℕ}
    (hx : (formSize r.a r.b:ℝ) ≤ Y) (hi : InScale Y I) (J : ℕ) :
    ∑ n ∈ I, ‖(r.level J).row n - r.full n‖ ≤ capCost r.a r.b J * Y := by
  let G := fun j => positivePart ((r.s j).finitePart (r.c j) r.z)
  have hp := lin_in_scale r.forms hx hi
  let N := ⌊(formSize r.a r.b:ℝ)*Y⌋₊
  calc
    _ ≤ ∑ n ∈ I, ∑ j,
        ‖r.site J j (lin (r.a j) (r.b j) n) - G j (lin (r.a j) (r.b j) n)‖ := by
      refine sum_le_sum fun n hn => ?_
      have hh := fun j => (mem_Ioc.mp (hp n hn j)).1
      rw [full,arithmeticRow,siteRow,r.row_eq J hh,← mul_sub,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (r.weight.2 n)).trans
      exact prod_change _ (fun j _ => r.site_bound J j _)
        (fun j _ => positivePart_bound ((r.s j).finite_disk _ _).2.1 _)
    _ ≤ ∑ _j : Fin k, 2*(N:ℝ)/(2:ℝ)^J := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => (lin_sum_le (u:=fun n => ‖r.site J j n - G j n‖)
        (r.forms.2.1 j) (fun n hn => hp n hn j) (fun _ _ => norm_nonneg _)).trans
        (r.site_loss J j N)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,capCost]
      have hy := (Nat.cast_nonneg _).trans hx
      have hn : (N:ℝ) ≤ (formSize r.a r.b:ℝ)*Y := Nat.floor_le (by positivity)
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (2:ℝ)^J))
          (Nat.cast_nonneg k)).trans_eq
      ring

theorem full_limit (d : ℕ) :
    Tendsto (fun J => residueMoment (d+1) (r.level J).modulus (r.level J).row)
      atTop (𝓝 (haarMoment d r.a r.b r.M r.z r.s r.c r.w)) := by
  obtain ⟨L,hl,hv⟩ := sampled_periods d r.modulus_pos r.row_weight r.full_bound
    (fun {J N} hJ hN ε hε => by
      filter_upwards [hN.eventually_ge_atTop (formSize r.a r.b),
        hJ.eventually (capCost_small r.a r.b hε)] with i hn hc
      rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
      exact (r.loss (Nat.cast_le.mpr hn) (closedDyad_inScale (Nat.cast_nonneg _)) _).trans
        (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
  have he := (haar_limits r.forms r.pos r.weight
    (fun j => (Nat.cast_le.mpr (r.conductors j)).trans r.split) r.s d).2
  rwa [← tendsto_nhds_unique hv he]

theorem small_limit (d : ℕ) :
    Tendsto (fun J => residueMoment (d+1) (r.level J).Q (r.level J).U)
      atTop (𝓝 (haarMoment d r.a r.b r.M r.W r.s r.c r.w)) := by
  have h := (haar_limits r.forms r.pos r.weight (z:=(r.W:ℝ)) (c:=r.c)
    (fun j => Nat.cast_le.mpr (r.conductors j)) r.s d).1
  rw [Nat.floor_natCast] at h
  exact h

/-- The full Haar estimate of Section 7 for the actual finite-prime factors. -/
theorem rate (d : ℕ) :
    |haarMoment d r.a r.b r.M r.z r.s r.c r.w -
      ‖r.scalar‖^(2^(d+1)) * haarMoment d r.a r.b r.M r.W r.s r.c r.w| ≤
      constant d k / r.W :=
  le_of_tendsto ((r.full_limit d).sub ((r.scalar_limit.norm.pow _).mul (r.small_limit d))).abs
    (Eventually.of_forall fun J => (finite_tail (r.level J) r.low.1 d).1)

end Split

def half (f : ℕ → ℂ) (n : ℕ) := (2:ℂ)⁻¹ * f n

theorem norm_half (f : ℕ → ℂ) (n : ℕ) : ‖half f n‖ = 2⁻¹ * ‖f n‖ := by
  rw [half,norm_mul,norm_inv]
  norm_num

theorem residue_half (f : ℕ → ℂ) (d q : ℕ) :
    residueMoment (d+1) q (half f) =
      (2:ℝ)⁻¹^(2^(d+1)) * residueMoment (d+1) q f := by
  have h : half f = (fun n => f n * (2:ℂ)⁻¹) := funext fun _ => mul_comm _ _
  rw [h,residue_eq,moment_scale,norm_inv,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,← residue_eq]
  norm_num

theorem sample_half (f : ℕ → ℂ) (d n : ℕ) :
    sampleMoment (d+1) (half f) n = (2:ℝ)⁻¹^(2^(d+1)) * sampleMoment (d+1) f n := by
  unfold half
  rw [sample_scale _ (Nat.succ_pos d),norm_inv]
  norm_num

theorem of_scaled {A : ℝ} (hA : A ≠ 0) {v : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun i => A * v i) atTop (𝓝 L)) :
    Tendsto v atTop (𝓝 (A⁻¹ * L)) := by
  simpa only [inv_mul_cancel_left₀ hA] using h.const_mul A⁻¹

namespace Reading

variable {W : ℕ} (r : Reading k W)

theorem residual_eq (n : ℕ) : r.residual n = r.row n - r.U n * r.scalar := by
  rw [residual,row,mul_sub]

theorem half_weight : Weight r.modulus (half r.residual) := by
  have h : Weight r.modulus r.row := combine r.small r.disk
  constructor
  · intro n
    have hp : Function.Periodic r.U r.modulus :=
      periodic_enlarge r.small.1 (dvd_mul_right _ _)
    simp only [half,residual_eq,h.1 n,hp n]
  · intro n
    rw [norm_half,residual_eq]
    have hs : ‖r.row n - r.U n * r.scalar‖ ≤ 1 + 1 := (norm_sub_le (r.row n) (r.U n * r.scalar)).trans
      (add_le_add (h.2 n) (by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (r.small.2 n)).trans r.scalar_bound))
    exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans (by norm_num)

end Reading

namespace Split

variable (r : Split k)

theorem half_bound (n : ℕ) : ‖half r.centred n‖ ≤ 1 := by
  rw [norm_half,centred]
  have h : ‖r.small n * r.scalar‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (r.small_bound n)).trans r.scalar_bound
  linarith [norm_sub_le (r.full n) (r.small n * r.scalar),r.full_bound n]

theorem half_error (J n : ℕ) :
    ‖half (r.level J).residual n - half r.centred n‖ ≤
      ‖(r.level J).row n - r.full n‖ +
        (‖(r.level J).U n - r.small n‖ + ‖(r.level J).scalar - r.scalar‖) := by
  let t := r.level J
  rw [half,half,← mul_sub,norm_mul,norm_inv,Reading.residual_eq,centred,sub_sub_sub_comm]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : ‖(2:ℂ)‖⁻¹ ≤ 1)).trans
  exact (norm_sub_le _ _).trans (add_le_add le_rfl
    (two_factor_change (t.small.2 n) r.scalar_bound))

theorem residual_mass {J N : ℕ → ℕ} (hJ : Tendsto J atTop atTop) (hN : Tendsto N atTop atTop) :
    negligible (fun i => (N i:ℝ))
      (fun i => ∑ n ∈ closedDyad (N i), ‖half (r.level (J i)).residual n - half r.centred n‖) := by
  intro ε hε
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp r.scalar_limit).comp hJ
  filter_upwards [hN.eventually_ge_atTop (formSize r.a r.b),
    hJ.eventually (capCost_small r.a r.b (show 0 < ε/4 by positivity)),
    ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with i hn hc hs
  let X := (N i : ℝ)
  have hx : (formSize r.a r.b:ℝ) ≤ X := Nat.cast_le.mpr hn
  have h₁ : 1 ≤ X := (Nat.one_le_cast.mpr (formSize_pos r.a r.b)).trans hx
  have h₀ : 0 ≤ X := by positivity
  have H := closedDyad_inScale h₀
  change ‖(r.level (J i)).scalar - r.scalar‖ < ε/4 at hs
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  apply (sum_le_sum fun n _ => r.half_error (J i) n).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hₐ := (r.loss hx H (J i)).trans (mul_le_mul_of_nonneg_right hc h₀)
  have hᵤ := (arithmetic_cap r.forms r.pos r.weight r.conductors hx H r.s (J i)).trans
    (mul_le_mul_of_nonneg_right hc h₀)
  have hₛ := mul_le_mul (closedDyad_card h₁) hs.le (norm_nonneg _) (by positivity)
  exact (add_le_add hₐ (add_le_add hᵤ hₛ)).trans_eq (by unfold X; ring)

/-- The centred Haar moment exists. Evaluate it either on complete quotients
or along increasing dyadic samples of the actual centred arithmetic row. -/
theorem centred_rate (d : ℕ) :
    ∃ L : ℝ, Tendsto (fun J => residueMoment (d+1) (r.level J).modulus (r.level J).residual)
        atTop (𝓝 L) ∧
      Tendsto (sampleMoment (d+1) r.centred) atTop (𝓝 L) ∧
      |L| ≤ constant d k / r.W := by
  obtain ⟨L,h₁,h₂⟩ := sampled_periods d r.modulus_pos (fun J => (r.level J).half_weight)
    r.half_bound r.residual_mass
  simp only [residue_half] at h₁
  have h₃ := of_scaled (by positivity : (2:ℝ)⁻¹^(2^(d+1)) ≠ 0)
    (v:=fun J => residueMoment (d+1) (r.level J).modulus (r.level J).residual) h₁
  refine ⟨_,h₃,of_scaled (by positivity) ?_,
    le_of_tendsto h₃.abs (Eventually.of_forall fun J => (finite_tail (r.level J) r.low.1 d).2)⟩
  simpa only [← sample_half] using
    (show Tendsto (fun n => sampleMoment (d+1) (half r.centred) n) atTop (𝓝 L) from h₂)

end Split
end
end AffineElliott.Fibre
end
