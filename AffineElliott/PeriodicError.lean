module

public import AffineElliott.PeriodicWave
public import AffineElliott.WindowIntegral

/-! # Endpoint and periodic errors for unweighted phases -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {q : ℕ} {I : Finset ℕ} {w : ℕ → ℂ} {X u v : ℝ} {χ : DirichletCharacter ℂ q}

theorem periodic_sums (hq : 0 < q) (hw : Weight q w) (m n : ℕ) (h : m ≤ n) :
    ‖∑ x ∈ Ico m n, (w x - cycle q w)‖ ≤ 4*q := by
  have e (x) : w x - cycle q w = discrepancy q w (x+1) - discrepancy q w x := by
    rw [discrepancy_next,add_sub_cancel_left]
  simp_rw [e]
  rw [sum_Ico_sub _ h]
  exact (norm_sub_le _ _).trans ((add_le_add (discrepancy_bound hq hw n)
    (discrepancy_bound hq hw m)).trans_eq (by ring))

theorem periodic_count (hq : 0 < q) (hw : Weight q w) (hi : InScale X I) :
    ‖(∑ n ∈ I, w n) - (I.card:ℂ) * cycle q w‖ ≤ 4*q := by
  have he : I.card * cycle q w = ∑ _ ∈ I, cycle q w := by rw [sum_const,nsmul_eq_mul]
  rw [he,← sum_sub_distrib]
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨m,n,h,e⟩ := hi.endpoints h
  rw [e]
  exact periodic_sums hq hw _ _ h.le

theorem periodic_window (hq : 0 < q) (hw : Weight q w) (hx : 0 ≤ X)
    (hu : X ≤ u) (hv : v ≤ 2*X) (huv : u ≤ v) (hi : IntervalPoints u v I) :
    ‖(∑ n ∈ I, w n) - ((v-u:ℝ):ℂ) * cycle q w‖ ≤ 4*q + 2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (I.card * cycle q w) _).trans
    (add_le_add (periodic_count hq hw (hi.inScale hu hv)) ?_)
  rw [← sub_mul,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cycle_norm hq hw.2)).trans
    (count_endpoints hx hu hv huv hi)

theorem char_cycle_zero [NeZero q] (hχ : χ ≠ 1) : cycle q (fun n => χ n) = 0 := by
  rw [cycle,← sum_zmod]
  simp only [ZMod.natCast_zmod_val,MulChar.sum_eq_zero_of_ne_one hχ,zero_div]

theorem char_prefix [NeZero q] (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, χ n‖ ≤ 4*q := by
  have hw : Weight q (fun n => χ n) := ⟨fun n => by simp,fun n => χ.norm_le_one _⟩
  have h := periodic_sums (NeZero.pos _) hw 1 (N+1) (by omega)
  rw [show Ioc 0 N = Ico 1 (N+1) by ext; simp; omega]
  simpa only [char_cycle_zero hχ,sub_zero] using h

end
end AffineElliott
end
