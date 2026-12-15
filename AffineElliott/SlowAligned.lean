module

public import AffineElliott.CutoffRoom

/-! # An aligned character on the original signal and on its centered error -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s : PhaseSite} {c : Candidate} {b : ℕ} {ψ : DirichletCharacter ℂ b}
  {X x y t δ r : ℝ} {H : ℕ → ℂ}

def PhaseSite.unwind (s : PhaseSite) (H : ℕ → ℂ) (n : ℕ) :=
  lowPart s.cutoff (ratio s.f H) n * observe s.cutoff (ratio s.B H) n

theorem PhaseSite.unwind_eq (h : Phase H) {n : ℕ} (hn : 0 < n) :
    s.value n = H n * s.unwind H n := by
  obtain ⟨ha,hb⟩ := parts_pos s.cutoff hn
  rw [PhaseSite.value,marked,positivePart,ite_eq_right hn.ne',PhaseSite.unwind,
    ← split_input h.1.disk s.cutoff hn,mul_mul_mul_comm (H _),lowPart,observe,
    ratio_mul _ h ha,ratio_mul _ h hb]

theorem PhaseSite.unwind_bound (s : PhaseSite) (hH : Phase H) (n : ℕ) (hn : 0 < n) :
    ‖s.unwind H n‖ ≤ 1 := by
  rw [PhaseSite.unwind,norm_mul,(low_phase _ (ratio_phase s.phase hH)).2 _ hn,one_mul]
  exact s.ratio_bound hH _ (parts_pos _ hn).2

theorem PhaseSite.unwind_mul (hH : Phase H) {d n : ℕ} (hd : 0 < d) (hz : (d:ℝ) ≤ s.cutoff)
    (hn : 0 < n) : s.unwind H (d*n) = ratio s.f H d * s.unwind H n := by
  rw [PhaseSite.unwind,PhaseSite.unwind,(low_phase _ (ratio_phase s.phase hH)).1.2.2 _ _ hd hn,
    observe_flat le_rfl _ d hd (smooth_of_le hd hz) n hn,lowPart,smooth_of_le hd hz,mul_assoc]

theorem aligned_value [NeZero b] (s : PhaseSite)
    (ha : Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ))) (hx : 0 < x) :
    tested ψ 0 x s.value = tmean c.t x (unitsOnly b (s.unwind c.H)) * x := by
  rw [tmean,div_mul_cancel₀ _ (by exact_mod_cast hx.ne'),tested]
  refine sum_congr rfl fun n hn => ?_
  have h := (mem_Ioc.mp hn).1
  rw [PhaseSite.unwind_eq c.phase h,mul_comm (c.H n),mul_assoc _ (c.H n),Candidate.H,
    fullTwist_pair c.primitive ha 0 c.t h,add_zero,unitsOnly]
  split <;> simp

theorem wave_average_small (ht : 0 < |t|) (hx : 0 < x) :
    ‖waveAverage t x‖ ≤ 1/|t| := by
  have h : |t| ≤ ‖(t:ℂ)*Complex.I+1‖ := by
    simpa using Complex.abs_im_le_norm ((t:ℂ)*Complex.I+1)
  rw [waveAverage,norm_div,powerPhase_norm t hx]
  exact one_div_le_one_div_of_le ht h

theorem DriftRange.base {z V κ : ℝ} (hr : DriftRange s s.cutoff z κ V)
    (hx : 0 < x) (hX : s.cutoff ≤ X) (he : |log x-log X| ≤ V^60)
    (ht : CofactorRoom c.t x s.cutoff (V^60) (V^25))
    (hd : distSq s.f (twist c.χ c.t) s.cutoff ≤ κ^2 * log (log s.cutoff)) :
    ‖tmean c.t x (s.unwind c.H)‖ ≤ 84000/V^24 + ‖waveAverage c.t x‖ := by
  let f := ratio s.f c.H
  have hf := ratio_phase s.phase c.phase
  have hL (p : ℕ) (hp : p.Prime) (h : s.cutoff < p) : lowPart s.cutoff f p = 1 := by
    rw [low_prime hf s.cutoff hp,ite_eq_right (not_le.mpr h)]
  have hm : MassBound (lowPart s.cutoff f) V := by
    refine fit_mass s.phase (low_phase _ hf) hr.kpos ?_ hL hr.mertens hd hr.growth
    intro p hp
    rw [low_prime hf _ hp]
    split <;> simp [Candidate.H]
  have h := middle_drift_room hr.large (hr.pos.trans_le hX)
    (hr.cutoff_log.trans (log_le_log hr.pos hX)) hr.cutoff hr.cutoff_log hx he ht
    (low_phase _ hf) hm (s.ratio_bound c.phase)
    (flat_convolution (low_phase _ hf) hL (observe_flat le_rfl _))
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add h ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (tmean_bound _ (hr.pos.trans_le hX)
    (s.unwind_bound c.phase))

theorem DriftRange.error {z V κ : ℝ} (hr : DriftRange s s.cutoff z κ V)
    (hx : 0 < x) (hX : s.cutoff ≤ X) (he : |log x-log X| ≤ V^60/2)
    (ht : CofactorRoom c.t x s.cutoff (V^60) (V^25))
    (hd : distSq s.f (twist c.χ c.t) s.cutoff ≤ κ^2 * log (log s.cutoff)) :
    ‖tmean c.t x (s.centered X z c.H)‖ ≤ 86000/V^19 := by
  have hf := ratio_phase s.phase c.phase
  refine residual_drift_room hr.large (hr.pos.trans_le hX) (hr.cutoff_log.trans (log_le_log hr.pos hX))
    hr.small hr.power hr.cutoff hr.cutoff_log hx he ht (low_phase z hf) ?_ ?_
    (middle_phase _ _ hf) ?_ (s.ratio_bound c.phase)
    (s.middle_bound _ c.phase) (s.middle_convolution _ c.phase)
    (s.low_convolution _ c.phase hr.nested)
  · refine fit_mass s.phase (low_phase _ hf) hr.kpos ?_ ?_ hr.mertens hd hr.growth
    · intro p hp
      rw [low_prime hf _ hp]
      split <;> simp [Candidate.H]
    intro p hp h
    rw [low_prime hf _ hp,ite_eq_right (not_le.mpr (hr.nested.trans_lt h))]
  · intro p hp h
    rw [low_prime hf z hp,ite_eq_right (not_le.mpr h)]
  refine fit_mass s.phase (middle_phase _ _ hf) hr.kpos ?_ ?_ hr.mertens hd hr.growth
  · intro p hp
    rw [middle_prime hf _ _ hp]
    split <;> simp [Candidate.H]
  intro p hp h
  rw [middle_prime hf _ _ hp,ite_eq_right (fun k => not_le.mpr h k.2)]

theorem slow_shifts (b : ℕ) (hr : 0 < r) :
    ∀ᶠ y : ℝ in atTop, ∀ d : ℕ, 0 < d → d ≤ b → ∀ X : ℝ, 0 < X →
      |log (r*X/d)-log X| ≤ (slowScale y)^60/4 := by
  have he : ∀ᶠ y : ℝ in atTop, ∀ d ∈ Ioc 0 b, ∀ X : ℝ, 0 < X →
      |log (r*X/d)-log X| ≤ (slowScale y)^60/4 := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    have hd' := (mem_Ioc.mp hd).1
    filter_upwards [cutoff_shift (r/d) (by positivity)] with y h X hx
    rw [← div_mul_eq_mul_div]
    exact h _ hx
  exact he.mono fun _ h d hd he => h d (mem_Ioc.mpr ⟨hd,he⟩)

theorem slow_aligned [NeZero b] (ψ : DirichletCharacter ℂ b) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y : ℝ in atTop, ∀ X : ℝ, y ≤ X →
    ∀ (s : PhaseSite) (c : Candidate), s.cutoff = y →
    Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ)) → |c.t| ≤ (log y)^10 →
    distSq s.f (twist c.χ c.t) y ≤ fitCost 1 * log (log y) →
    (T ≤ |c.t| → ‖tested ψ 0 (r*X) s.value‖ ≤ δ*X) ∧
      ‖tested ψ 0 (r*X) (s.residual X (slowSplit y) c.H)‖ ≤ δ*X := by
  have hb : 0 < b := NeZero.pos b
  have hb' : 0 ≤ log b := log_nonneg (by exact_mod_cast hb)
  let T := ((1+log b)*2*r)/δ
  have ht : 0 < T := by unfold T;positivity
  refine ⟨T,ht,?_⟩
  filter_upwards [slow_shifts b hr,slow_range,slowScale_grows.eventually_ge_atTop (86000*T),
    slowSplit_grows.eventually_ge_atTop (b:ℝ),cutoff_room] with y hs h hV hz hR
  rintro X hX s c rfl ha hc hd
  have hu := h s rfl
  have hv : 1 ≤ slowScale s.cutoff := by linarith [hu.large]
  have hx := hu.pos.trans_le hX
  have hx' := mul_pos hr hx
  have he (w : ℕ → ℂ) (h : ∀ d, d ∣ b → 0 < d → ∀ m, 0 < m →
      w (d*m) = ratio s.f c.H d * w m)
      (he' : ∀ d : ℕ, 0 < d → d ≤ b → ‖tmean c.t (r*X/d) w‖ ≤ 2/T) :
      ‖tmean c.t (r*X) (unitsOnly b w) * (r*X:ℝ)‖ ≤ δ * X := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx'.le]
    refine (mul_le_mul_of_nonneg_right (mask_bound hb hx' (by positivity)
      (ratio_phase s.phase c.phase).1.2.1 h he') hx'.le).trans_eq ?_
    unfold T
    field_simp
  constructor
  · intro hct
    rw [aligned_value s ha hx']
    refine he _ (fun d hd hd' n hn => PhaseSite.unwind_mul c.phase hd'
      ((Nat.cast_le.mpr (Nat.le_of_dvd hb hd)).trans (hz.trans hu.nested)) hn) ?_
    intro d h h'
    have hp : 0 < r*X/d := by positivity
    have hg := hs d h h' X hx
    have hw := hu.base hp hX (by linarith [abs_nonneg (log (r*X/d)-log X)])
      (hR _ _ hc) hd
    have h₁ := le_self_pow₀ hv (show 24 ≠ 0 by decide)
    have hl : 84000/(slowScale s.cutoff)^24 ≤ 1/T :=
      (div_le_div_iff₀ (by positivity) ht).mpr (by linarith)
    have hh := (wave_average_small (ht.trans_le hct) hp).trans (one_div_le_one_div_of_le ht hct)
    exact hw.trans ((add_le_add hl hh).trans_eq (by ring))
  rw [tested_aligned s X hu.nested ha 0 hx',add_zero,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply le_trans (div_le_self (norm_nonneg _) (by norm_num))
  refine he _ (fun d hd hd' n hn => s.centered_mul X c.phase hu.nested hd'
    ((Nat.cast_le.mpr (Nat.le_of_dvd hb hd)).trans hz) hn) ?_
  intro d h h'
  have hg := hs d h h' X hx
  have hp : 0 < r*X/d := by positivity
  refine (hu.error hp hX (by linarith [abs_nonneg (log (r*X/d)-log X)]) (hR _ _ hc) hd).trans ?_
  rw [div_le_div_iff₀ (by positivity) ht]
  linarith [le_self_pow₀ hv (show 19 ≠ 0 by decide)]

end
end AffineElliott
end
