module

public import AffineElliott.Dyadic
public import AffineElliott.Height
public import AffineElliott.Cutoff

/-! # Simultaneous prefix inversion from the unmarked dyadic case -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Every sufficiently large ordinary correlation controls every prime cutoff
up to a prescribed power of its endpoint, with one list of twisting heights.
Only the case α = 1 of the dyadic assertion is needed. -/
theorem prefix_inverse {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ j, MultiplicativeDisk (f j)) →
        Weight M w → η*N < ‖partialSum (entry a b f w) N‖ →
        ∃ t : Fin k → ℝ, Resonance (beta a b) t N C ∧
          ∀ j, ∀ Z : ℝ, Z ≤ (N:ℝ)^d → Close (f j) Z C (t j) := by
  obtain ⟨K,hK,h⟩ := hi (η/2) (by positivity)
  refine ⟨K+4*(2*d:ℕ),by linarith [Nat.cast_nonneg (α:=ℝ) (2*d)],?_⟩
  obtain ⟨X₀,h₀⟩ := eventually_atTop.mp h
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show 0<η/4 by positivity)
  filter_upwards [scale_floor hη,ht.eventually (eventually_ge_atTop X₀)] with N hn hN f w hf hw hu
  obtain ⟨Y,hy,hyn,I,hI,hs⟩ := extract_scale (bounded_entry a b hf hw) hη hu
  obtain ⟨hy1,hy2⟩ := hn Y hy
  have hy0 : 0 < Y := by linarith
  have hm := h₀ Y (le_trans hN hy.le) I hI f f hf (fun j => (hf j).2.1) w hw (fun _ => Y)
    (by intro j; simp [exp_log hy0])
  rw [plain_sum a b hf] at hm
  obtain ⟨t,hr,hc⟩ := hm hs.le
  refine ⟨t,fun l => (hr l).trans ?_,fun j Z hz => close_move (hf j) hy1 ?_ (hc j)⟩
  · exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (pow_le_pow_left₀ hy0.le hyn _)
      (by positivity) (by positivity)
  · rw [pow_mul]
    exact hz.trans (pow_le_pow_left₀ (by positivity) hy2 _)

/-- Extract one common constant for the heights, conductors and squared
distances. It does not depend on the functions, weight, site or cutoff. -/
theorem prefix_capture {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} (ha : Forms a b)
    (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) (d : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ j, MultiplicativeDisk (f j)) →
        Weight M w → η*N < ‖partialSum (entry a b f w) N‖ →
        ∀ j, ∃ t : ℝ, |t| ≤ K * (N:ℝ)^(k-1) ∧
          ∀ Z : ℝ, Z ≤ (N:ℝ)^d → Close (f j) Z K t := by
  obtain ⟨C,hC,h⟩ := prefix_inverse hi hη d
  have hC0 : 0≤C := by linarith
  have hu : C ≤ amplification (beta a b) * C := le_mul_of_one_le_left hC0 (amplification_ge _)
  refine ⟨_,hC.trans hu,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N hn hN f w hf hw hs j
  obtain ⟨t,hr,ht⟩ := hn f w hf hw hs
  refine ⟨t j,height_bound ha.2.2 (by exact_mod_cast hN) hC0 hr j,?_⟩
  intro Z hz
  obtain ⟨q,hq,hq',χ,hχ,hχ'⟩ := ht j Z hz
  exact ⟨q,hq,hq'.trans hu,χ,hχ,hχ'.trans hu⟩

/-- Conductor and frequency ranges for a large prefix, allowing an arbitrary
polynomial cutoff with a constant independent of that cutoff's coefficient. -/
theorem varying {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} (ha : Forms a b)
    (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : ℝ, A₀ ≤ A → A ≤ N →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ j, MultiplicativeDisk (f j)) →
        Weight M w → (∃ j, Far (f j) A (A*(N:ℝ)^(k-1))) →
        ‖partialSum (entry a b f w) N‖ ≤ η*N := by
  obtain ⟨K,hK,h⟩ := prefix_capture ha hi hη k
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [h] with N hn A hA han f w hf hw hj
  by_contra! hs
  obtain ⟨j,hj⟩ := hj
  obtain ⟨t,ht,hc⟩ := hn f w hf hw hs j
  have hz : A*(N:ℝ)^(k-1) ≤ (N:ℝ)^k := calc
    _ ≤ (N:ℝ)*(N:ℝ)^(k-1) := mul_le_mul_of_nonneg_right han (by positivity)
    _ = _ := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel ha.1]
  obtain ⟨q,hq,hk,χ,_,he⟩ := hc _ hz
  have hm := hj q hq (by linarith) χ t
    (ht.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  linarith

/-- Effective reduction to uniform strong nonpretentiousness. All sites
other than j and the periodic weight can be chosen after N is known. -/
theorem strong_bound {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} (ha : Forms a b)
    (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) (j : Fin k)
    {g : ℕ → ℂ} (hs : Strong g) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ i, MultiplicativeDisk (f i)) →
        Weight M w → f j = g → ‖partialSum (entry a b f w) N‖ ≤ η*N := by
  obtain ⟨K,hK,h⟩ := prefix_capture ha hi hη k
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^k) atTop atTop :=
    (tendsto_pow_atTop ha.1.ne').comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hlim.eventually (strong_excludes hs K),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)] with N hn ht hN f w hf hw he
  by_contra! hu
  obtain ⟨t,hb,hc⟩ := hn f w hf hw hu j
  rw [he] at hc
  refine ht t (hb.trans ?_) (hc _ le_rfl)
  calc
    _ ≤ (N:ℝ)*(N:ℝ)^(k-1) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel ha.1]

end
end AffineElliott
end
