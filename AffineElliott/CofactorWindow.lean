module

public import AffineElliott.SmoothDrift
public import AffineElliott.SmoothTail
public import AffineElliott.Windows

/-! # A common rough-divisor window for nearby real endpoints -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {x x' y t K U : ℝ} {B : ℕ → ℂ} {d : ℕ}

def observe (y : ℝ) (B : ℕ → ℂ) (n : ℕ) := B (rough y n)

theorem observe_mean (B : ℕ → ℂ) (t y : ℝ) (hx : 0 < x) :
    tmean t x (observe y B) =
      ∑ d ∈ largeParts y ⌊x⌋₊, outerTerm B (smoothTest y) t x d := by
  have e : tmean t x (observe y B) = tmean t x (marked y (fun _ => 1) B) :=
    tmean_congr t x fun n hn => by simp [observe,marked,positivePart,hn.ne']
  exact e.trans (marked_tmean _ hx _ _ _)

theorem observe_bound (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (t y : ℝ) (hx : 0 < x) (hd : 0 < d) :
    ‖outerTerm B (smoothTest y) t x d‖ ≤
      ((smallParts y (⌊x⌋₊/d)).card:ℝ)/x := by
  rw [outer_norm _ _ _ _ hd]
  have hd' := show (0:ℝ) < d by positivity
  refine (mul_le_mul (div_le_div_of_nonneg_right (hB d hd) hd'.le)
    (smooth_size _ _ _ (show 0 < x/d by positivity)) (norm_nonneg _)
    (by positivity : (0:ℝ) ≤ 1/d)).trans_eq ?_
  rw [Nat.floor_div_natCast]
  field_simp

def commonWindow (x' y K U : ℝ) : Finset ℕ :=
  (largeParts y ⌊x'⌋₊).filter fun d : ℕ =>
    3*K ≤ log x' - log d ∧ log x' - log d ≤ 2*U*log y

theorem window_sub (hx : 0 < x) (hK : 1 ≤ K) (he : |log x - log x'| ≤ K) :
    commonWindow x' y K U ⊆ largeParts y ⌊x⌋₊ := by
  intro d hd
  obtain ⟨e,l,_⟩ := mem_filter.mp hd
  obtain ⟨⟨h,_⟩,r⟩ := mem_large.mp e
  exact mem_large.mpr ⟨⟨h,(log_floor_iff h hx).mpr (by linarith [(abs_le.mp he).1])⟩,r⟩

theorem window_weight (hy : 1 ≤ y) (hly : 1 ≤ log y) (hU : 2 ≤ U)
    (hx' : 1 ≤ x') (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (K : ℝ) :
    ∑ d ∈ commonWindow x' y K U, ‖B d‖/d ≤ 200*U := by
  have hx := Nat.floor_pos.mpr hx'
  have h₀ := zero_lt_one.trans_le hly
  have h₁ : 0 < U := by linarith
  have h : ∑ d ∈ commonWindow x' y K U, 1/(d:ℝ) ≤ 1 + 64*(1+2*U*log y)/log y := by
    refine rough_window hy hly hx (by positivity) fun d hd => ?_
    obtain ⟨e,_,k⟩ := mem_filter.mp hd
    exact ⟨e,by linarith [log_le_log (Nat.cast_pos.mpr hx) (Nat.floor_le (zero_le_one.trans hx'))]⟩
  refine le_trans (sum_le_sum ?_) (h.trans ?_)
  · intro d hd
    exact div_le_div_of_nonneg_right (hB d (mem_large.mp (mem_filter.mp hd).1).1.1) (by positivity)
  field_simp
  nlinarith

theorem window_missed (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 1 ≤ x) (hx' : 1 ≤ x') (he : |log x-log x'| ≤ K)
    (h : d ∈ largeParts y ⌊x⌋₊ \ commonWindow x' y K U) :
    log x - log d < 4*K ∨ U*log y ≤ log ⌊x⌋₊ - log d := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  obtain ⟨⟨hd,_⟩,l⟩ := mem_large.mp h
  rw [abs_le] at he
  by_contra! e
  have hm := (log_floor_lower hx).2
  have hg : K + 1 ≤ U * log y := by nlinarith only [hk,hly,hU]
  exact h' (mem_filter.mpr ⟨mem_large.mpr ⟨⟨hd,
    (log_floor_iff hd (zero_lt_one.trans_le hx')).mpr (by linarith)⟩,l⟩,by
    exact ⟨by linarith,by linarith⟩⟩)

theorem window_restrict (hy : 1 ≤ y) (hly : 1 ≤ log y) (hK : 1 ≤ K) (hk : K ≤ log y)
    (hU : 2 ≤ U) (hx : 0 < x) (hx' : 0 < x') (hxx : 4*K ≤ log x)
    (he : |log x-log x'| ≤ K) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (t : ℝ) :
    ‖tmean t x (observe y B) -
      ∑ d ∈ commonWindow x' y K U, outerTerm B (smoothTest y) t x d‖ ≤
        320*K/log y + 6/U := by
  let T := largeParts y ⌊x⌋₊ \ commonWindow x' y K U
  let f (d : ℕ) := outerTerm B (smoothTest y) t x d
  have h₁ := (log_nonneg_iff hx).mp (by linarith)
  have h₂ := (log_nonneg_iff hx').mp (by linarith [(abs_le.mp he).2])
  have hu : 0 < U := by linarith
  rw [observe_mean _ _ _ hx]
  apply (sum_restrict (f:=f) (window_sub hx hK he)).trans
  rw [← sum_filter_add_sum_filter_not T (fun d : ℕ => log x - log d < 4*K)]
  apply add_le_add
  · let S := T.filter fun d : ℕ => log x - log d < 4*K
    have hb : ∑ d ∈ S, 1/(d:ℝ) ≤ 64*(1+4*K)/log y := by
      refine sum_rough_late hy hly h₁ (by linarith) fun d hd => ?_
      obtain ⟨e,r⟩ := mem_filter.mp hd
      refine ⟨(mem_sdiff.mp e).1,?_,r.le⟩
      rintro rfl
      rw [Nat.cast_one,log_one,sub_zero] at r
      exact r.not_ge hxx
    refine le_trans (sum_le_sum ?_) (hb.trans (div_le_div_of_nonneg_right (by linarith)
      (by linarith)))
    intro d hd
    have hp := (mem_large.mp (mem_sdiff.mp (mem_filter.mp hd).1).1).1.1
    refine (outer_bound (g:=B) (h:=smoothTest y) t hx hp (fun n _ => ?_)).trans
      (div_le_div_of_nonneg_right (hB d hp) (by positivity))
    unfold smoothTest
    split <;> simp
  · let S := T.filter fun d : ℕ => ¬ log x - log d < 4*K
    have hb : ∑ d ∈ S, ((smallParts y (⌊x⌋₊/d)).card:ℝ) ≤ 6/U*⌊x⌋₊ := by
      refine long_tail (Nat.floor_pos.mpr h₁) hy hly hu fun d hd => ?_
      obtain ⟨e,r⟩ := mem_filter.mp hd
      exact ⟨(mem_sdiff.mp e).1,
        (window_missed hly hK hk hU h₁ h₂ he e).resolve_left r⟩
    have hh := hb.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by positivity))
    rw [← div_le_iff₀ hx,sum_div] at hh
    exact le_trans (sum_le_sum fun d hd => observe_bound hB t y hx
      (mem_large.mp (mem_sdiff.mp (mem_filter.mp hd).1).1).1.1) hh

end
end AffineElliott
end
