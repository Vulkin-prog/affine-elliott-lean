module

public import AffineElliott.Windows
public import AffineElliott.Outer

/-! # The missing-candidate case of subtraction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
variable {y α c ε A D X : ℝ} {f B : ℕ → ℂ}

/-- Raw data at one phase site. The cofactor test need not be multiplicative. -/
structure PhaseSite where
  cutoff : ℝ
  f : ℕ → ℂ
  B : ℕ → ℂ
  phase : Phase f
  bounded : ∀ n, 0 < n → ‖B n‖ ≤ 1

def PhaseSite.admissible (s : PhaseSite) (X α : ℝ) : Prop :=
  exp ((log X)^α) ≤ s.cutoff ∧ s.cutoff ≤ X

def PhaseSite.value (s : PhaseSite) := marked s.cutoff s.f s.B

theorem marked_bound (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hb : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (y : ℝ) (n : ℕ) : ‖marked y f B n‖ ≤ 1 := by
  by_cases h : n = 0
  · simp [h,marked,positivePart]
  obtain ⟨u,v⟩ := parts_pos y (Nat.pos_of_ne_zero h)
  simp only [marked,positivePart,ite_eq_right h,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb _ v)).trans (hf _ u)

theorem PhaseSite.bound (s : PhaseSite) (n : ℕ) : ‖s.value n‖ ≤ 1 :=
  marked_bound s.phase.1.2.1 s.bounded _ _

theorem PhaseSite.acts (s : PhaseSite) {d n : ℕ} (hd : 0 < d) (hy : (d:ℝ) ≤ s.cutoff)
    (hn : 0 < n) : s.value (d*n) = s.f d * s.value n := by
  have he := smooth_of_le hd hy
  simp only [PhaseSite.value,marked,positivePart,ite_eq_right hn.ne',
    ite_eq_right (Nat.mul_pos hd hn).ne',smooth_mul _ hd hn,rough_mul _ hd hn,
    rough_of_small hd he,one_mul,he,s.phase.1.2.2 d _ hd (parts_pos _ hn).1,mul_assoc]

@[instance_reducible] def PhaseSite.signal (s : PhaseSite) : Signal where
  value := s.value
  phase d := if d = 0 then 1 else s.f d
  bound := s.bound
  unit d := by split; simp; exact s.phase.2 _ (by omega)

theorem PhaseSite.fixed {X : ℕ → ℝ} {s : ℕ → PhaseSite} (hX : Tendsto X atTop atTop)
    (hα : 0 < α) (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α) :
    FixedDilations (fun i => (s i).value) (fun i => (s i).f) := by
  intro d hd
  have h := tendsto_exp_atTop.comp ((log_power_grows hα).comp hX)
  filter_upwards [hs,h.eventually_ge_atTop d] with i hi he
  exact ⟨(s i).phase.2 _ hd,fun _ hn => (s i).acts hd (he.trans hi.1) hn⟩

theorem HasFit.enlarge (h : HasFit f X y A c) (hL : 1 ≤ log X) (hX : 1 ≤ X)
    (he : A ≤ D) (hε : c ≤ ε) : HasFit f X y D ε := by
  obtain ⟨q,hq,hl,χ,hχ,t,ht,hd⟩ := h
  exact ⟨q,hq,hl.trans (rpow_le_rpow_of_exponent_le hL he),χ,hχ,t,
    ht.trans (rpow_le_rpow_of_exponent_le hX he),
    hd.trans (mul_le_mul_of_nonneg_right hε (log_nonneg hL))⟩

/-- Absence of a candidate, with exactly the exponents needed in Lemma 3.2. -/
theorem no_fit_control {X : ℕ → ℝ} {s : ℕ → PhaseSite} (hX : Tendsto X atTop atTop)
    (hc : 0 < c) (hα : 8*c ≤ α) (hε : 9*c ≤ ε)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hn : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop, ¬HasFit (s i).f (X i) (s i).cutoff A ε) :
    PrimeAction X (fun i => (s i).signal) α ∧ TwistSavings X (fun i => (s i).signal) c := by
  constructor
  · filter_upwards [hs] with i hi p hp h n h'
    change (s i).value (p*n) =
      (if p = 0 then 1 else (s i).f p) * (s i).value n
    rw [ite_eq_right hp.ne_zero]
    exact (s i).acts hp.pos (h.trans hi.1) h'
  intro A hA
  refine ⟨264,by norm_num,?_⟩
  filter_upwards [hX.eventually (missing_estimate hA hc hα),hs,hn (A+A) (by linarith),
    (tendsto_log_atTop.comp hX).eventually_ge_atTop 1,hX.eventually_ge_atTop 1]
    with i hw hi hm hL hx
  intro q hq hQ χ t ht u hu hus
  have h := hw _ hi.1 hi.2 _ _ (s i).phase.1 (s i).bounded
    (fun h => hm (h.enlarge hL hx le_rfl hε)) _ hQ χ t ht u hu hus
  simp only [twist,← mul_assoc] at h
  exact h

theorem no_fit_array {X : ℕ → ℝ} {s : ℕ → PhaseSite} (hX : Tendsto X atTop atTop)
    (hα : 0 < α) (hε : 0 < ε) (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hn : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop, ¬HasFit (s i).f (X i) (s i).cutoff A ε) :
    ArrayControl X (fun i => (s i).signal) := by
  have hc : 0 < min α ε / 10 := by positivity
  have h := no_fit_control hX hc (by linarith [min_le_left α ε])
    (by linarith [min_le_right α ε]) hs hn
  exact ⟨hX,⟨α,hα,h.1⟩,_,hc,h.2⟩

end
end AffineElliott
end
