module

public import AffineElliott.PowerMellin
public import Chowla.Archimedean.Transfer
public import Chowla.MarkedArithmetic.SceneBounds

/-! # The power scale and the precise terminal ranges -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Mellin Chowla.Ladder Chowla.Terminal
open Chowla.MarkedArithmetic Chowla.PrimeTwist Chowla.LogWeight
open ErdosGRH
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {c α E : ℝ}
variable {D : Scene} {a b B C G K β : ℝ} {j : ℕ}

/-- Common twist and arbitrary periodic weights on disjoint subintervals.
An empty interval can be used to omit a start. -/
def Sharp (D : Scene) (G K : ℝ) :=
  ∀ (t : ℝ), |t| ≤ D.x^G →
  ∀ (A : Finset ℕ) (J : ℕ → Finset ℕ), Windows A J D.x →
    (A.card:ℝ) * D.h ≤ 3*D.x →
  ∀ (q : ℕ → ℕ) (ψ : ℕ → ℕ → ℂ),
    (∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K) →
    (∀ i ∈ A, Function.Periodic (ψ i) (q i)) →
    (∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) →
    ∑ i ∈ A, ‖∑ n ∈ J i, @tagged D.sig D.S D.U D.j n * ψ i n *
      (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤ D.x/K

/-- The grid may sample every interval in a disjoint family of blocks. -/
theorem length_budget (w : D.Window a b B C) (hk : K ≤ D.Q) {v : ℝ} (hv : 0 ≤ v)
    (h : v * D.h ≤ 3*D.x) : v * (D.Q:ℝ)^5 * K ≤ D.x := by
  have hq := w.Q_two
  have h₁ : 3 * (D.Q:ℝ)^6 ≤ D.h := by
    apply le_trans _ w.long
    calc
      _ ≤ (D.Q:ℝ)^2 * (D.Q:ℝ)^6 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by decide)
  apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ v * (D.Q:ℝ)^5)).trans
  linarith [mul_le_mul_of_nonneg_left h₁ hv]

theorem period_power (w : D.Window a b B C) (hα' : α ≤ 1)
    (hb : 0 < β) (hh : 8*β ≤ α) (hc : 10^20 ≤ power D.x (α/4)) :
    1 ≤ (D.P:ℝ)^β ∧ (D.P:ℝ)^β < D.P ∧ (D.P:ℝ)^β ≤ power D.x α ∧
      D.x*(10^20 / power D.x α)*((D.P:ℝ)^β)^2 ≤ D.x / (D.P:ℝ)^β := by
  have hp : (1:ℝ) < D.P := by exact_mod_cast w.posP
  have hx := w.large
  have hr := w.scale
  have hr' : 0 < R D.x := by linarith
  have h₁ := mul_le_mul_of_nonneg_left w.upperP hb.le
  have h₂ := mul_le_mul_of_nonneg_right hh hr'.le
  have h₃ := mul_nonneg hb.le hr'.le
  refine ⟨Real.one_le_rpow hp.le hb.le, Real.rpow_lt_self_of_one_lt hp (by linarith),?_,?_⟩
  · rw [rpow_def_of_pos (by linarith)]
    exact exp_le_exp.mpr (by linarith)
  have hh' : (10:ℝ)^20 * ((D.P:ℝ)^β)^3 ≤ power D.x α := by
    apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
    unfold power
    rw [rpow_def_of_pos (by linarith),← exp_natCast_mul,← exp_add]
    exact exp_le_exp.mpr (by push_cast; linarith)
  have hu := power_pos D.x α
  field_simp
  linarith

theorem sharp_of_target (w : D.Window a b B C) (hb : 1000000 ≤ b)
    (hs : SceneBounds D D.j) (hα : α ≤ 1) (hp : 0 < β) (hh : 8*β ≤ α)
    (hc : 10^20 ≤ power D.x (α/4))
    (hq : (10*B) * R D.x ≤ log D.x)
    (hm : 3*((R D.x)^5*(2+2*((D.j:ℝ)+1)))^(D.j+1) ≤ power D.x α)
    (ht : @Target D.sig ℕ D.x G B (power D.x α) D.j) :
    Sharp D G ((D.P:ℝ)^β) := by
  have hP : (D.P:ℝ) ≤ D.Q := by exact_mod_cast hs.order
  have hx := log_pos w.large
  have hx' := zero_lt_one.trans w.large
  have h₁ : (log D.x)^44 ≤ D.Q := by
    apply (log_le_log_iff (by positivity) w.Q_pos).mp
    rw [log_pow]
    change (↑(44:ℕ) : ℝ) * R D.x ≤ _
    push_cast
    linarith [w.lowerQ,mul_le_mul_of_nonneg_right hb (zero_le_one.trans w.scale),w.scale]
  have h₂ : (D.Q:ℝ) ≤ D.x^((1:ℝ)/10) := by
    apply (log_le_log_iff w.Q_pos (by positivity)).mp
    rw [log_rpow hx']
    linarith [w.upperQ]
  obtain ⟨hK,hK',hK'',hcost⟩ := period_power w hα hp hh hc
  have hT := hs.outer
  have hd := hs.separate
  rw [outer_band] at hT hd
  intro t hτ A J hw hv q ψ hq hψ hu
  have hh' := ht hs.inner hT hP hd h₁ h₂ w.upperQ hm hK hK' hK'' hτ hw
    (length_budget w (hK'.le.trans hP) (Nat.cast_nonneg _) hv) q ψ hq hψ hu
  rw [← outer_band] at hh'
  exact hh'.trans hcost

theorem power_moment (hα : 0 < α) (j : ℕ) :
    ∀ᶠ x : ℝ in atTop, 3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ power x α := by
  filter_upwards [moment_room j 0,rate_lt_exp 2 hα] with x h h'
  exact h.trans h'.le

theorem power_transfer (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ht : TwistSavings X σ c) (hα : 0 < α) (hα' : α ≤ 1) (hc : 4*α < c)
    (hβ : 0 < β) (hβ' : 8*β ≤ α)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hG : 0 ≤ G) (j : ℕ) :
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      Sharp ⟨σ i,Z i,P,Q,h,S,j⟩ G ((P:ℝ)^β) := by
  have hz := hn.control hs
  have h₁ := scene_bounds (half_pos ha) hb (by linarith : b ≤ 2*B) hC j
  have h₂ := mellin hGRH ℕ hz (hn.savings hs.1 (by linarith) ht) hc hα hα' (2*B) hG j
  filter_upwards [to_window hs.1 hn ha hb hB C,
    (tendsto_arrays hz).eventually (along_iff.mp h₁),h₂,
    ((power_large (by positivity : 0 < α/4)).comp hz.1).eventually_ge_atTop (10^20),
    hz.1.eventually (log_room (10*(2*B))),hz.1.eventually (power_moment hα j)]
    with i hw hbds hm hcost hroom hmoment
  intro P Q h S w
  exact sharp_of_target (D:=⟨σ i,Z i,P,Q,h,S,j⟩) (a:=a/2) (b:=b) (B:=2*B) (C:=C)
    (hw P Q h S w) hb (hbds P Q h S (hw P Q h S w)) hα' hβ hβ' hcost hroom hmoment hm

/-- The saving exponent can be fixed before the band exponents, length
range, height range, number of marks and the choice of terminal base. -/
theorem archimedean_power (hGRH : DirichletLNonvanishingRightOfHalf) (hs : ArrayControl X σ) :
    ∃ β : ℝ, 0 < β ∧ ∀ {Z : ℕ → ℝ} {E a b B C G : ℝ}, Near X Z E →
      0 < a → 1000000 ≤ b → b ≤ B → 0 < C → 0 ≤ G → ∀ j : ℕ,
        ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
          Sharp ⟨σ i,Z i,P,Q,h,S,j⟩ G ((P:ℝ)^β) := by
  obtain ⟨c,hc,ht⟩ := hs.2.2
  let α := min 1 (c/8)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 1 := min_le_left ..
  have hh : 4*α < c := by linarith [show α ≤ c/8 from min_le_right ..]
  refine ⟨α/8,by positivity,?_⟩
  intro Z E a b B C G hn
  exact power_transfer hGRH hs hn ht hα hα' hh (by positivity) (by linarith)

end LastBlock

end
end AffineElliott
end
