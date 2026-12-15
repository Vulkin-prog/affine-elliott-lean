module

public import AffineElliott.Prefix
public import AffineElliott.Harmonic

/-! # Varying functions and corrected Elliott, conditional on dyadic inversion -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Corollary 1.2 for real cutoffs. The assertion extends to arbitrary
periodic disk weights of fixed period, including the constant one. -/
theorem varying_real {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : Forms a b) (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
        (∀ j, MultiplicativeDisk (f j)) → Weight M w →
        (∃ j, Far (f j) A (A*X^(k-1))) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X := by
  obtain ⟨K,hK,h⟩ := prefix_capture ha hi hη k
  refine ⟨K+1,by linarith,fun A hA => ?_⟩
  have hp := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    (tendsto_nat_floor_atTop (α:=ℝ))
  filter_upwards [tendsto_nat_floor_atTop.eventually h,
    hp.eventually (eventually_ge_atTop (A*2^(k-1))),eventually_ge_atTop 1] with X hn hx hu f w hf hw hj
  let N := ⌊X⌋₊
  have hn1 : 1 ≤ N := Nat.le_floor (by simpa)
  have hw1 : (1:ℝ) ≤ N := by exact_mod_cast hn1
  have hx1 : X ≤ 2*N := by linarith [show X < N+1 by exact Nat.lt_floor_add_one X]
  have hy : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hA' : 0 ≤ A := by linarith
  by_contra! hlarge
  have hl := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy hη.le) hlarge
  obtain ⟨j,hj⟩ := hj
  obtain ⟨t,ht,hc⟩ := hn f w hf hw hl j
  have hz : A*X^(k-1) ≤ (N:ℝ)^k := calc
    _ ≤ A*(2*N:ℝ)^(k-1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx1 _) hA'
    _ = A*2^(k-1)*(N:ℝ)^(k-1) := by rw [mul_pow,mul_assoc]
    _ ≤ (N:ℝ)*(N:ℝ)^(k-1) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel ha.1]
  obtain ⟨q,hq,hq',χ,_,hu⟩ := hc _ hz
  have h' := hj q hq (by linarith) χ t (ht.trans (mul_le_mul (by linarith)
    (pow_le_pow_left₀ (by positivity) hy _) (by positivity) hA'))
  linarith

/-- Corollary 1.3, ordinary means with arbitrary variation at all other
sites. Real endpoints need not be integral. -/
theorem corrected_ordinary {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : Forms a b) (hi : InverseAt a b M 1)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ)
    (hf : ∀ X, ∀ i, MultiplicativeDisk (f X i)) (hw : ∀ X, Weight M (w X))
    (he : ∀ X, f X j = g) :
    Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_nat_floor_atTop.eventually (strong_bound ha hi (half_pos hε) j hs),
    eventually_gt_atTop 0] with X hn hx
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_lt_iff₀ hx]
  exact (hn _ _ (hf X) (hw X) (he X)).trans_lt
    ((mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (half_pos hε).le).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) hx))

/-- A uniform mass threshold. Once the harmonic mass is large, the functions
at other sites and the weight may even be chosen separately for each window. -/
theorem corrected_log_uniform {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : Forms a b) (hi : InverseAt a b M 1)
    (j : Fin k) {g : ℕ → ℂ} (hs : Strong g) {ε : ℝ} (he : 0<ε) :
    ∃ B : ℝ, ∀ U V : ℝ, U ≤ V → B < mass ⌊U⌋₊ ⌊V⌋₊ →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ i, MultiplicativeDisk (f i)) →
        Weight M w → f j = g → ‖logMean (entry a b f w) U V‖ < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (strong_bound ha hi (half_pos he) j hs)
  refine ⟨(2+N)/(ε/2), fun U V huv hm f w hf hw hj => ?_⟩
  exact (large_mass (bounded_entry a b hf hw) huv (half_pos he)
    (fun n hn => hN n hn f w hf hw hj) hm).trans_eq (by ring)

/-- The logarithmic conclusion on any family of real windows with
divergent harmonic mass, again allowing the other inputs to vary. -/
theorem corrected_log {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (ha : Forms a b) (hi : InverseAt a b M 1)
    {j : Fin k} {g : ℕ → ℂ} (hs : Strong g)
    {ι : Type} {l : Filter ι} {U V : ι → ℝ} (huv : ∀ᶠ i in l, U i ≤ V i)
    (hm : Tendsto (fun i => mass ⌊U i⌋₊ ⌊V i⌋₊) l atTop)
    (f : ι → Fin k → ℕ → ℂ) (w : ι → ℕ → ℂ)
    (hf : ∀ i j, MultiplicativeDisk (f i j)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) :
    Tendsto (fun i => logMean (entry a b (f i) (w i)) (U i) (V i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := corrected_log_uniform ha hi j hs hε
  filter_upwards [hm.eventually (eventually_gt_atTop B),huv] with i h1 h2
  rw [dist_zero_right]
  exact hB _ _ h2 h1 _ _ (hf i) (hw i) (hj i)

end
end AffineElliott
end
