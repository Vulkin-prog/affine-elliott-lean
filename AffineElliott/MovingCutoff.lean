module

public import AffineElliott.TailTwist
public import AffineElliott.Prefix

/-! # A frequency test with no prescribed order of the two thresholds -/
open Real Finset Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott.Frequency
@[expose] public section

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X A : ℝ}

/-- The additional cost of observing more primes. -/
def penalty (X Z : ℝ) := log (log (max X Z) / log X)

theorem penalty_zero {Z : ℝ} (hx : 1 < X) (hz : Z ≤ X) : penalty X Z = 0 := by
  rw [penalty,max_eq_left hz,div_self (log_pos hx).ne',log_one]

theorem penalty_ge (hx : 1 < X) (Z : ℝ) : 0 ≤ penalty X Z := by
  apply log_nonneg
  exact (one_le_div (log_pos hx)).mpr (log_le_log (zero_lt_one.trans hx) (le_max_left ..))

/-- The same character and height work for all real prime cutoffs. -/
def Tracks (f : ℕ → ℂ) (X K t : ℝ) :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ∧ ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧
    ∀ Z : ℝ, |distSq f (twist χ t) Z - penalty X Z| ≤ K

theorem Tracks.enlarge {f : ℕ → ℂ} {K H t : ℝ} (h : Tracks f X K t) (he : K ≤ H) :
    Tracks f X H t := by
  obtain ⟨q,hq,hq',χ,hχ,h⟩ := h
  exact ⟨q,hq,hq'.trans he,χ,hχ,fun Z => (h Z).trans he⟩

theorem tracks_of_close :
    ∀ᶠ X : ℝ in atTop, ∀ (f : ℕ → ℂ), MultiplicativeDisk f → ∀ K t : ℝ,
      0 ≤ K → Close f X K t → ∃ r, |r-t| ≤ 1/log X ∧ Tracks f X (K+2660) r := by
  filter_upwards [transfer,eventually_gt_atTop 1] with X hs hx f hf K t hk hc
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := hc
  obtain ⟨r,hr,hr',ht⟩ := hs f hf q χ t
  refine ⟨r,hr,q,hq,by linarith,χ,hχ,fun Z => ?_⟩
  have hn (Y : ℝ) : 0 ≤ distSq f (twist χ r) Y :=
    sum_nonneg fun _ hp => div_nonneg (summand_budget hf χ r (mem_filter.mp hp).2).1 (by positivity)
  rcases le_total Z X with hz|hz
  · rw [penalty_zero hx hz,sub_zero,abs_of_nonneg (hn Z)]
    linarith [distance_mono hf χ r hz]
  · rw [penalty,max_eq_right hz]
    have he := abs_le.mp (ht Z hz)
    apply abs_le.mpr
    constructor <;> linarith [hn X]

/-- At every site of a large prefix, choose the primitive character and
the height before choosing how many primes to inspect. -/
theorem prefix_tracks (ha : Forms a b) (hi : InverseAt a b M 1) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ j, MultiplicativeDisk (f j)) →
        Weight M w → η*X < ‖partialSum (entry a b f w) ⌊X⌋₊‖ →
        ∀ j, ∃ t : ℝ, |t| ≤ K * X^(k-1) ∧ Tracks (f j) X K t := by
  obtain ⟨K,hK,h⟩ := prefix_capture ha hi hη 2
  refine ⟨K+2660,by linarith,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually h,eventually_ge_atTop 2,tracks_of_close,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hn hx htrack hl f w hf hw hs j
  let N := ⌊X⌋₊
  have h₁ : (2:ℝ) ≤ N := by
    exact_mod_cast (show 2 ≤ N by exact Nat.le_floor (by simpa))
  have h₂ : X ≤ (N:ℝ)^2 := by
    nlinarith [show X < N+1 by exact Nat.lt_floor_add_one X]
  have h₃ : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
  have h₄ : 1 ≤ X^(k-1) := one_le_pow₀ (by linarith)
  have hl' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₃ hη.le) hs
  obtain ⟨t,ht,hc⟩ := hn f w hf hw hl' j
  obtain ⟨r,hr,hr'⟩ := htrack (f j) (hf j) K t (by linarith) (hc X h₂)
  have he := ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₃ _) (zero_le_one.trans hK))
  have hlog : 1/log X ≤ 1 := one_div_le_one_div_of_le zero_lt_one hl |>.trans_eq (by norm_num)
  refine ⟨r,?_,hr'⟩
  rw [← sub_add_cancel r t]
  exact (abs_add_le ..).trans (by linarith)

/-- The cutoff at which a proposed fit fails is allowed to depend on
both the character and the frequency. -/
theorem adaptive (ha : Forms a b) (hi : InverseAt a b M 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ C → ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → ∀ t : ℝ, |t| ≤ C*X^(k-1) →
          ∃ Z : ℝ, C + penalty X Z < distSq (f j) (twist χ t) Z) →
        ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X := by
  obtain ⟨C,hC,h⟩ := prefix_tracks ha hi hη
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hx f w hf hw hj
  by_contra! hs
  obtain ⟨j,hj⟩ := hj
  obtain ⟨t,ht,q,hq,hq',χ,hχ,hd⟩ := hx f w hf hw hs j
  obtain ⟨Z,hZ⟩ := hj q hq hq' χ hχ t ht
  exact hZ.not_ge (sub_le_iff_le_add.mp (abs_le.mp (hd Z)).2)

/-- A direct elementary majorant for the specific cutoff in Corollary 1.2. -/
theorem penalty_bound (k : ℕ) (hx : 1 < X) (hl : 1 ≤ log X) (ha : 1 ≤ A) :
    penalty X (A*X^(k-1)) ≤ (A+k)/2 := by
  have hxp := zero_lt_one.trans hx
  have hlp := zero_lt_one.trans_le hl
  have hap := zero_lt_one.trans_le ha
  have hk : ((k-1:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have hb : log (max X (A*X^(k-1))) ≤ (A+k)*log X := by
    have h1 : log X ≤ (A+k)*log X := le_mul_of_one_le_left hlp.le
      (ha.trans (le_add_of_nonneg_right (by positivity)))
    have h2 : log (A*X^(k-1)) ≤ (A+k)*log X := by
      rw [log_mul hap.ne' (by positivity),log_pow,add_mul]
      exact add_le_add ((log_le_sub_one_of_pos hap).trans ((sub_le_self _ zero_le_one).trans
        (le_mul_of_one_le_right hap.le hl))) (mul_le_mul_of_nonneg_right hk hlp.le)
    rcases max_choice X (A*X^(k-1)) with h|h
    · rwa [h]
    · rwa [h]
  have hmax : 1 < max X (A*X^(k-1)) := hx.trans_le (le_max_left ..)
  refine (log_le_log (div_pos (log_pos hmax) hlp) ((div_le_iff₀ hlp).mpr hb)).trans ?_
  have h₂ : 0 < (A+k)/2 := by positivity
  have hd := log_le_sub_one_of_pos h₂
  rw [log_div (by positivity) (by norm_num)] at hd
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- A version of Corollary 1.2 uniform over the entire quadrant, with
tests only at primitive characters. This includes k = 1. -/
theorem uniform_varying (ha : Forms a b) (hi : InverseAt a b M 1) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, A₀ ≤ A →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A → ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → ∀ t : ℝ,
        |t| ≤ A*X^(k-1) → A ≤ distSq (f j) (twist χ t) (A*X^(k-1))) →
      ‖partialSum (entry a b f w) ⌊X⌋₊‖ ≤ η*X := by
  obtain ⟨C,hC,h⟩ := adaptive ha hi hη
  refine ⟨2*C+k+1,by linarith [Nat.cast_nonneg (α:=ℝ) k],?_⟩
  filter_upwards [h,eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hs hx hl A hA f w hf hw hj
  have hca : C ≤ A := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine hs f w hf hw ?_
  obtain ⟨j,hj⟩ := hj
  refine ⟨j,fun q hq hq' χ hχ t ht => ⟨A*X^(k-1),?_⟩⟩
  refine lt_of_lt_of_le ?_ (hj q hq (hq'.trans hca) χ hχ t (ht.trans
    (mul_le_mul_of_nonneg_right hca (pow_nonneg (zero_lt_one.trans hx).le _))))
  linarith [penalty_bound k hx hl (hC.trans hca)]

end
end AffineElliott.Frequency
end
