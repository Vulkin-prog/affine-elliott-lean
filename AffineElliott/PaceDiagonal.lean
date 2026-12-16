module

public import AffineElliott.FlexibleMaximum

/-! # Extraction of a fixed positive exponent -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Levels (Word)
open Chowla.Direct (Geometry Grid NativeWord)
open ErdosGRH
variable {a b B C : ℝ} {j s d k m u h : ℕ} {p q : ℝ} {D : Scene}
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E β : ℝ}

/-- The first occurrence, including the case of repeated dyads. -/
def dose (Y : ℕ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ n, Y n = x then (R x)^(1/((Nat.find h:ℝ)+1)) else log (R x)

theorem dose_image (Y : ℕ → ℝ) (n : ℕ) (hr : 1 ≤ R (Y n)) :
    (R (Y n))^(1/((n:ℝ)+1)) ≤ dose Y (Y n) := by
  have h : ∃ i, Y i = Y n := ⟨n,rfl⟩
  rw [dose,dite_eq_left h]
  refine rpow_le_rpow_of_exponent_le hr (one_div_le_one_div_of_le (by positivity) ?_)
  exact add_le_add_left (Nat.cast_le.mpr (Nat.find_min' h rfl)) _

theorem dose_slow (Y : ℕ → ℝ) (k : ℕ) : ∀ᶠ x in atTop, dose Y x ^ k < R x := by
  have he : ∀ᶠ x : ℝ in atTop, ∀ i ∈ range k, Y i < x :=
    (eventually_all_finset _).mpr fun i _ => eventually_gt_atTop _
  filter_upwards [he,Chowla.Ladder.R_tendsto.eventually_gt_atTop 1,basePace.slow k]
    with x h hr hb
  unfold dose
  split
  · rename_i hv
    have hi : k ≤ Nat.find hv := by
      by_contra! hlt
      exact (h _ (mem_range.mpr hlt)).ne (Nat.find_spec hv)
    have hr' : 0 ≤ R x := by linarith
    rw [← rpow_mul_natCast hr']
    apply lt_of_lt_of_eq _ (rpow_one _)
    apply rpow_lt_rpow_of_exponent_lt hr
    rw [one_div,inv_mul_lt_iff₀ (by positivity)]
    linarith [Nat.cast_le (α:=ℝ) |>.mpr hi]
  · exact hb

/-- A single admissible growth function majorizing all members of a
putative counterexample sequence. -/
@[instance_reducible] def patched (Y : ℕ → ℝ) : Pace where
  size x := max (log (R x)) (dose Y x)
  major _ := le_max_left ..
  slow k := by
    filter_upwards [basePace.slow k,dose_slow Y k] with x hb hd
    rcases le_total (dose Y x) (log (R x)) with h|h
    · rw [max_eq_left h]
      exact hb
    · rw [max_eq_right h]
      exact hd

/-- Uniformity in a slow function, with a threshold allowed to depend on
that function, forces a fixed positive logarithmic exponent. -/
theorem extract_exponent (hz : Tendsto Z atTop atTop) (M : ℕ → ℝ → Prop)
    (hm : ∀ᶠ i in atTop, ∀ p q : ℝ, p ≤ q → M i q → M i p)
    (he : ∀ G : Pace, ∀ᶠ i in atTop, M i (@tempo G (Z i))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ i in atTop, M i ((R (Z i))^δ) := by
  by_contra h
  have bad (n : ℕ) : ∃ i, n ≤ i ∧ ¬ M i (R (Z i)^(1/((n:ℝ)+1))) := by
    apply frequently_atTop.mp _ n
    apply not_eventually.mp
    exact fun hn => h ⟨1/((n:ℝ)+1),by positivity,by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) n],hn⟩
  choose f hf using bad
  let Y : ℕ → ℝ := fun n => Z (f n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((he (patched Y)).and hm).and ((Chowla.Ladder.R_tendsto.comp hz).eventually_ge_atTop 1))
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hN (f N) (hf N).1
  exact (hf N).2 (h₂ _ _ ((dose_image Y N h₃).trans (le_max_right ..)) h₁)

end LastBlock

end
end AffineElliott
end
