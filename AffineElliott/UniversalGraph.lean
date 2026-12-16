module

public import AffineElliott.GraphThreshold
public import AffineElliott.PowerGraph

/-! # The full power graph for every class of unit tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.MarkedArithmetic Chowla.MarkedGraph
open Chowla.Ladder (R R_tendsto)
open Chowla.Levels (Word)
variable {D : Scene} {a b B C T α : ℝ} {j : ℕ}

theorem loglog_power (hα : 0 < α) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (R x)^k ≤ power x α := by
  filter_upwards [R_tendsto.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp R_tendsto).eventually_ge_atTop k,
    rate_lt_exp 2 hα] with x hr hk he
  change (k:ℝ) ≤ log (R x) at hk
  apply le_trans _ he.le
  unfold rate
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow,sq]
  exact mul_le_mul_of_nonneg_right hk ((Nat.cast_nonneg _).trans hk)

theorem mark_cheap (hα : 0 < α) (j : ℕ) :
    ∀ᶠ x : ℝ in atTop, markRoot ((R x)^5) j ≤ power x α := by
  filter_upwards [R_tendsto.eventually_ge_atTop (2+2*(j:ℝ)),loglog_power hα (6*j)] with x h he
  have hr : 0 ≤ R x := by linarith
  apply le_trans _ he
  rw [pow_mul,pow_succ (R x) 5]
  unfold markRoot
  gcongr

/-- The same exponents as for polynomial phases, now simultaneously
for every class of local tests, with no bound on its complexity. -/
theorem universal_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j : ℕ) (hα : 0 < α) (hα' : 16*α ≤ 1) :
    ∀ᶠ D in scenes a b B C j, let T := power D.x α;
      ∀ M : ℕ → Word → Prop, D.Many (T^3) M → D.Graphical (T^3) (1/T^16) M := by
  filter_upwards [window,scene_acts,scene_scale,scene_nu ha hb hB hC j,
    large_x.eventually (mark_cheap hα j),
    ((power_large hα).comp large_x).eventually_ge_atTop 200] with D hw act hs hd hm ht
  have hc : (power D.x α)^16 ≤ (D.U.card:ℝ) := by
    apply le_trans _ (count_outer hw.1 hb)
    unfold power
    rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hα' (zero_le_one.trans hw.1.scale)]
  rw [←hw.2] at hm
  exact fun _ => many_graph act hs (hw.1.graph_primes (by linarith)) hd.1 ht hm hc

end LastBlock

end
end AffineElliott
end
