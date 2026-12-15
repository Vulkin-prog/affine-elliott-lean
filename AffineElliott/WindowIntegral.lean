module

public import AffineElliott.Cells
public import AffineElliott.PrimeEnds

/-! # Endpoint uniformity for the real integral over a dyadic window -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open MeasureTheory intervalIntegral
variable {u v X : ℝ} {I : Finset ℕ} {φ : ℝ → ℝ}

theorem IntervalPoints.inScale (hi : IntervalPoints u v I) (hu : X ≤ u) (hv : v ≤ 2*X) :
    InScale X I := by
  refine ⟨⟨?_⟩,fun n hn => ⟨hu.trans (hi.1 n hn).1,(hi.1 n hn).2.trans hv⟩⟩
  intro m hm n hn j hj
  rcases (show m ≤ j from hj.1).eq_or_lt with rfl|h
  · exact hm
  rcases (show j ≤ n from hj.2).eq_or_lt with rfl|h'
  · exact hn
  exact hi.2 j ((hi.1 m hm).1.trans_lt (Nat.cast_lt.mpr h))
    ((Nat.cast_lt.mpr h').trans_le (hi.1 n hn).2)

theorem IntervalPoints.short (hi : IntervalPoints u v I) (hu : 0 ≤ u) (he : I = ∅) :
    v ≤ u+1 := by
  by_contra! h
  have hh := hi.2 (⌊u⌋₊+1) (by simpa using Nat.lt_floor_add_one u)
    (by simpa using (show (⌊u⌋₊:ℝ)+1 < v by linarith [Nat.floor_le hu]))
  simp [he] at hh

theorem IntervalPoints.edges {m n : ℕ} (hi : IntervalPoints u v (Ico m n))
    (hu : 0 ≤ u) (hn : m < n) : |u - m| ≤ 1 ∧ |v - n| ≤ 1 := by
  obtain ⟨hl,hr⟩ := hi.1 m (mem_Ico.mpr ⟨le_rfl,hn⟩)
  have h₁ : (m:ℝ) ≤ u+1 := by
    by_contra! h
    have hh := hi.2 (⌊u⌋₊+1) (by simpa using Nat.lt_floor_add_one u)
      (by simpa using (show (⌊u⌋₊:ℝ)+1 < v by linarith [Nat.floor_le hu]))
    have hm : (m:ℝ) ≤ ((⌊u⌋₊+1:ℕ):ℝ) := Nat.cast_le.mpr (mem_Ico.mp hh).1
    push_cast at hm
    linarith [Nat.floor_le hu]
  have h₂ : v ≤ n := le_of_not_gt fun e => (lt_irrefl _ (mem_Ico.mp
    (hi.2 n (hl.trans_lt (Nat.cast_lt.mpr hn)) e)).2)
  have h₃ := (hi.1 (n-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).2
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h₃
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem wave_integrable (hφ : Measurable φ) (u v : ℝ) :
    IntervalIntegrable (wave φ) volume u v := by
  have h : Measurable (wave φ) := by unfold wave; fun_prop
  exact (intervalIntegrable_const (c:=(1:ℝ))).mono_fun' h.aestronglyMeasurable
    (Eventually.of_forall fun x => (wave_norm φ x).le)

theorem wave_integral_bound (φ : ℝ → ℝ) (u v : ℝ) :
    ‖∫ x in u..v, wave φ x‖ ≤ |v-u| := by
  exact (norm_integral_le_of_norm_le_const (fun x _ => (wave_norm φ x).le)).trans_eq (by simp)

theorem cell_endpoints (hφ : Measurable φ) (hx : 0 ≤ X) (hu : X ≤ u) (hv : v ≤ 2*X)
    (huv : u ≤ v) (hi : IntervalPoints u v I) :
    ‖cellIntegral φ I - ∫ x in u..v, wave φ x‖ ≤ 2 := by
  have hu' := hx.trans hu
  rcases eq_empty_or_nonempty I with h|h
  · rw [cellIntegral,h,sum_empty,zero_sub,norm_neg]
    apply (wave_integral_bound _ _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    linarith [hi.short hu' h]
  obtain ⟨m,n,hm,rfl⟩ := (hi.inScale hu hv).endpoints h
  obtain ⟨h₁,h₂⟩ := hi.edges hu' hm
  have e : cellIntegral φ (Ico m n) = ∫ x in (m:ℝ)..n, wave φ x := by
    simpa only [cellIntegral,Nat.cast_add,Nat.cast_one] using
      sum_integral_adjacent_intervals_Ico (a:=fun i => (i:ℝ)) hm.le
        (fun _ _ => wave_integrable hφ _ _)
  rw [e,integral_interval_sub_interval_comm (wave_integrable hφ _ _)
    (wave_integrable hφ _ _) (wave_integrable hφ _ _)]
  exact (norm_sub_le _ _).trans ((add_le_add ((wave_integral_bound _ _ _).trans h₁)
    ((wave_integral_bound _ _ _).trans h₂)).trans_eq (by norm_num))

theorem count_endpoints (hx : 0 ≤ X) (hu : X ≤ u) (hv : v ≤ 2*X)
    (huv : u ≤ v) (hi : IntervalPoints u v I) : |I.card - (v-u)| ≤ 2 := by
  have h := cell_endpoints (φ:=fun _ => 0) measurable_const hx hu hv huv hi
  simpa [cellIntegral,wave,intervalIntegral.integral_const,smul_eq_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub] using h

end
end AffineElliott
end
