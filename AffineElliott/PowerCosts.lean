module

public import AffineElliott.PowerSlide

/-! # Fixed moments and logarithmic gains on the terminal ranges -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Ladder Chowla.MarkedArithmetic Chowla.MarkedGraph
open Chowla.Levels (Word)
variable {D : Scene} {a b B C η : ℝ} {j i d s n : ℕ} {P U H N L : ℝ}

/-- Cost at degree s+1. The extra p pays for both periods together. -/
def expense (s : ℕ) (p : ℝ) := ((factor s:ℝ)+1)*p

def charge (s : ℕ) : ℝ := 5 * (↑(2^(s+2):ℕ):ℝ) * ((factor s:ℝ)+1) * 512

theorem charge_pos (s : ℕ) : 0 < charge s := by unfold charge; positivity

def fixedMoment (s : ℕ) := 4 * 2^(s+2) * (factor s+1)

/-- At this sensitivity the threshold in graph extraction is easily met. -/
def sensitivity (x η : ℝ) := 512*(η*R x)

theorem fixed_enough {p : ℝ}
    (he : Envelope (2^(s+2)+fixedMoment s) i n P U H N L p)
    (hg : exp (5*(↑(2^(s+2):ℕ):ℝ)*expense s p) ≤ P) :
    Enough (s+1) i n P U H N L p (expense s p) := by
  have hp : 0 ≤ p := by linarith [he.big]
  refine ⟨?_,hg,_,fixedMoment s,he,le_rfl,?_⟩
  · unfold expense
    exact le_mul_of_one_le_left hp (by simp)
  · unfold expense fixedMoment
    push_cast
    exact le_of_eq (by ring)

/-- Uniformity in the number of integer starts and the sizes of the bands. -/
theorem range_cost (hη : 0 < η) (hc : charge s * η ≤ a) (i : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {n : ℕ} {P U H N L : ℝ},
      Range i n P U H N L (log (R x)) → exp (a*R x) ≤ P →
      Enough (s+1) i n P U H N L (sensitivity x η) (expense s (sensitivity x η)) := by
  have ht := (R_tendsto.const_mul_atTop hη).const_mul_atTop
    (show (0:ℝ) < 512 by norm_num)
  filter_upwards [ht.eventually_ge_atTop 64,R_tendsto.eventually_gt_atTop 0,
    R_tendsto.eventually_ge_atTop (↑(2^(s+2)+fixedMoment s:ℕ)),
    (tendsto_log_atTop.comp R_tendsto).eventually_ge_atTop (1792*i),
    rate_lt_exp 2 (by positivity : 0 < 512*η)]
    with x hp hr hT hi hi'
  intro n P U H N L h hP
  apply fixed_enough
  · apply h.envelope (by rwa [exp_log hr]) hp
    change 1792 * log (R x) * (i:ℝ) ≤ 512*(η*R x)
    change 1792*(i:ℝ) ≤ log (R x) at hi
    have hl := Real.log_nonneg (show 1 ≤ R x by
      linarith [h.large, log_le_sub_one_of_pos hr])
    have hh := exp_lt_exp.mp hi'
    linarith [mul_le_mul_of_nonneg_right hi hl]
  · apply le_trans _ hP
    apply exp_le_exp.mpr
    unfold expense sensitivity
    unfold charge at hc
    linarith [mul_le_mul_of_nonneg_right hc hr.le]

theorem power_mass (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B)
    (hC : 0 < C) (j : ℕ) (hη : 0 < η) (hc : charge 0 * η ≤ a) :
    ∀ᶠ D in scenes a b B C j, D.MassError (1/(power D.x η)^2) := by
  filter_upwards [scene_bounds ha hb hB hC j,window,
    large_x.eventually (range_cost hη hc (j+1)),
    (power_large hη |>.comp large_x).eventually_ge_atTop 40] with D h hw ht hT
  have hh : 0 < (D.h:ℝ) := Nat.cast_pos.mpr hw.1.h_pos
  have hP : exp (a*R D.x) ≤ D.P := (exp_le_exp.mpr hw.1.lowerP).trans_eq
    (exp_log (by exact_mod_cast (show 0 < D.P by have := hw.1.posP; omega)))
  have hcost := ht h.joint hP
  have hp : 0 ≤ sensitivity D.x η := by linarith [hcost.big]
  have hq : (factor 0:ℝ)*sensitivity D.x η ≤ expense 0 (sensitivity D.x η) := by
    unfold expense
    linarith
  have h₁ := slide_both h.inner h.outer (Nat.cast_le.mpr h.order) h.separate j
    hcost (Nat.cast_le.mpr (h.order.trans h.width)) (exp_log hh).ge hq D.X
  unfold Scene.MassError
  simp only [massAt_sub,hw.2]
  rw [two_mul D.X]
  apply h₁.trans
  have hs : 40*exp (-sensitivity D.x η/16) ≤ 1/(power D.x η)^2 := by
    change 40 ≤ power D.x η at hT
    have hu : 1 ≤ power D.x η := by linarith
    rw [show -sensitivity D.x η/16 = -((32:ℕ):ℝ)*(η*R D.x) by
      unfold sensitivity; push_cast; ring,neg_mul,exp_neg,exp_natCast_mul]
    change 40 * ((power D.x η)^32)⁻¹ ≤ _
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ power D.x η * power D.x η ^ 2 := by gcongr
      _ ≤ _ := by rw [one_mul,← pow_succ']; exact pow_le_pow_right₀ hu (by decide)
  linarith only [mul_le_mul_of_nonneg_right hs
    (show (0:ℝ) ≤ D.X * (D.h:ℝ) by positivity)]

end LastBlock

end
end AffineElliott
end
