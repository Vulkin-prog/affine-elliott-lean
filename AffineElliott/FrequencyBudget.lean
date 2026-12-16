module

public import AffineElliott.MovingCutoff
public import AffineElliott.MomentSize

/-! # Preserving simultaneous moment bounds as all prime cutoffs move -/
open Real Finset Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott.Frequency
@[expose] public section

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
  {r t v y : Fin k → ℝ} {α K X : ℝ}

/-- The change in each moment remembers the separate site cutoffs. -/
theorem change_in_moment (h : ∀ i, |r i - t i| ≤ 1/log (y i)) (v : Fin k → ℝ) (l : Fin k) :
    |moment v r l - moment v t l| ≤ ∑ i, |v i ^ l.val| / log (y i) := by
  rw [moment,moment,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [←mul_sub,abs_mul,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem move_fit (hr : Resonance v t X K) (hx : 1 ≤ X)
    (hy : ∀ i, 1 ≤ log (y i)) (h : ∀ i, |r i - t i| ≤ 1/log (y i)) :
    Resonance v r X (K + momentWeight v + 2660) := by
  intro l
  have hs : |moment v r l - moment v t l| ≤ momentWeight v := by
    refine (change_in_moment h v l).trans ((sum_le_sum (g := fun i => |v i ^ l.val|) ?_).trans ?_)
    · exact fun i _ => div_le_self (abs_nonneg _) (hy i)
    · exact single_le_sum (f := fun d : Fin k => ∑ i, |v i ^ d.val|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ l)
  have hw : 0 ≤ momentWeight v := by unfold momentWeight; positivity
  have h1 := one_le_pow₀ (n:=l.val) hx
  have h2 := le_mul_of_one_le_right hw h1
  rw [← sub_add_cancel (moment v r l) (moment v t l)]
  exact (abs_add_le ..).trans (by linarith [hr l])

/-- Strengthening of the dyadic inverse conclusion. At each site
one primitive character and one frequency work for every cutoff Z.
The relevant base for the penalty is the original y at that site. -/
def TrackedInverse (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (α : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 1 ≤ K ∧
    ∀ᶠ X : ℝ in atTop, ∀ (I : Finset ℕ), InScale X I →
      ∀ f B : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
      (∀ j n, 0<n → ‖B j n‖ ≤ 1) → ∀ w : ℕ → ℂ, Weight M w →
      ∀ y : Fin k → ℝ, (∀ j, exp ((log X)^α) ≤ y j ∧ y j ≤ X) →
      δ * X ≤ ‖markedSum a b f B y w I‖ →
      ∃ t : Fin k → ℝ, Resonance (beta a b) t X K ∧ ∀ j, Tracks (f j) (y j) K (t j)

theorem inverse_tracks (hα : 0 < α) (hi : InverseAt a b M α) : TrackedInverse a b M α := by
  intro δ hδ
  obtain ⟨K,hK,h⟩ := hi δ hδ
  have hw : 0 ≤ momentWeight (beta a b) := by unfold momentWeight; positivity
  refine ⟨K + momentWeight (beta a b) + 2660,by linarith,?_⟩
  have ht : Tendsto (fun X : ℝ => exp ((log X)^α)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop hα).comp tendsto_log_atTop)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (tracks_of_close.and
    (tendsto_log_atTop.eventually (eventually_ge_atTop 1)))
  filter_upwards [h,ht.eventually (eventually_ge_atTop Y),eventually_ge_atTop 1]
    with X hfit hX hx I hI f B hf hB w hw' y hy hsum
  obtain ⟨t,hr,hc⟩ := hfit I hI f B hf hB w hw' y hy hsum
  have hs (j) := hY (y j) (hX.trans (hy j).1)
  choose r hd hu using fun j => (hs j).1 (f j) (hf j) K (t j) (zero_le_one.trans hK) (hc j)
  exact ⟨r,move_fit hr hx (fun i => (hs i).2) hd,fun j => (hu j).enlarge (by linarith)⟩

end
end AffineElliott.Frequency
end
