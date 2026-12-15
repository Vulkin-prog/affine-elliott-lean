module

public import AffineElliott.PrimeMesh

/-! # Quantitative uniformity of the logarithmic height of a weighted prime -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X W K B : ℝ} {g : ℝ → ℝ}

theorem prime_integral_prefix (hX : 1 < X) (hW : 0 < W) (hw : |W-log X| ≤ 8)
    (hg : RLip K g) (hk : 0 ≤ K) (n : ℕ) (hn : n ≤ ⌊X⌋₊) :
    |(∑ p ∈ n.primesLE, logWeight p * g (log p / log X)) -
      W * ∫ t in (0:ℝ)..weightPrefix n / W, g t| ≤ 17*K*(weightPrefix n / W) := by
  induction n with
  | zero => simp [weightPrefix]
  | succ n ih =>
    specialize ih (by omega)
    rw [Nat.primesLE_succ]
    split_ifs with hp
    · have hs := weight_integral_cell hX hW hw (Nat.mem_primesLE.mpr ⟨hn,hp⟩) hg hk
      rw [sum_insert (by simp [Nat.mem_primesLE]),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hg.cont.intervalIntegrable 0 (weightPrefix n / W))
          (hg.cont.intervalIntegrable _ _), mul_add, add_comm (logWeight _ * _),
        add_sub_add_comm]
      exact (abs_add_le _ _).trans ((add_le_add ih hs).trans_eq (by ring))
    · simpa [weight_succ, hp] using ih

theorem prime_quadrature (hX : 1 < X) (hl : 8 < log X) (hg : RLip K g) (hk : 0 ≤ K)
    (hb : ∀ u ∈ unitInterval, |g u| ≤ B) :
    |primeQuadrature X g - log X * ∫ t in (0:ℝ)..1, g t| ≤ 17*K + 8*B := by
  let W := weightPrefix ⌊X⌋₊
  have hw : |W-log X| ≤ 8 := weight_mertens hX.le
  have hw' : 0 < W := by linarith [(abs_le.mp hw).1]
  have hh := prime_integral_prefix hX hw' hw hg hk _ le_rfl
  change |primeQuadrature X g - W * ∫ t in (0:ℝ)..W/W, g t| ≤ 17*K*(W/W) at hh
  rw [div_self hw'.ne', mul_one] at hh
  have hi : |∫ t in (0:ℝ)..1, g t| ≤ B := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (C := B) (f := g) (by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact hb t ⟨ht.1.le,ht.2⟩)
  apply (abs_sub_le _ (W * ∫ t in (0:ℝ)..1, g t) _).trans
  apply add_le_add hh
  rw [← sub_mul, abs_mul]
  exact mul_le_mul hw hi (abs_nonneg _) (by norm_num)

theorem prime_discount (hX : 1 < X) (hl : 256 ≤ log X) :
    primeQuadrature X (fun u => 1-u/2) ≤ (7/8) * log X := by
  have hg : RLip 1 (fun u : ℝ => 1-u/2) := by
    intro x y
    rw [Real.dist_eq, one_mul, show 1-x/2-(1-y/2) = (y-x)/2 by ring, abs_div,
      abs_sub_comm y x, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg (x-y)]
  have hb : ∀ u ∈ unitInterval, |1-u/2| ≤ 1 := fun u hu =>
    abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h := (abs_le.mp (prime_quadrature hX (by linarith) hg zero_le_one hb)).2
  have hi : ∫ t in (0:ℝ)..1, 1-t/2 = 3/4 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun t : ℝ => t/2) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
    norm_num
  rw [hi] at h
  linarith

theorem pd_quadrature {f : Profile → ℝ} (hX : 1 < X) (hl : 8 < log X) (hk : 0 ≤ K)
    (hf : RLip K f) (h0 : f 0 = 0) :
    |primeQuadrature X (fun u => pdMean (f ∘ stick u)) - log X * pdMean f| ≤ 42*K := by
  have hb (x : Profile) (hx : ‖x‖ ≤ 1) : |f x| ≤ K := by simpa [h0] using hf.ball hk hx
  have hh (u : ℝ) (hu : u ∈ unitInterval) : |pdMean (f ∘ stick u)| ≤ K := by
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := uniforms)
      (f := fun ω => f (stick u (pd ω))) (C := K)
      (Eventually.of_forall fun _ => hb _ (stick_norm hu (pd_bound _)))
    simpa [pdMean, Function.comp_def] using h
  rw [pdMean_rec hf.cont.measurable hb]
  exact (prime_quadrature hX hl (hf.pd_stick hk) (by positivity) hh).trans_eq (by ring)

end
end AffineElliott
end
