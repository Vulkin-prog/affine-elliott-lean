module

public import AffineElliott.RefinedSlopes

/-! # Sampling the real interval norm on all admissible blocks -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {u m N : ℕ} {X : ℝ}

def logRoot (d : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) (u m : ℕ) :=
  logMoment d a b t u m ^ (((2^(d+1):ℕ):ℝ)⁻¹)

theorem block_left (hX : 0 ≤ X) (hm : 0 < m) (h : Ico u (u+m) ⊆ closedDyad X) :
    X ≤ u :=
  ((closedDyad_inScale hX).2 u (h (mem_Ico.mpr ⟨le_rfl,by omega⟩))).1

theorem logRoot_bounds (ha : Forms a b) (hu : 2*shiftRadius (beta a b) ≤ u)
    (t : Fin k → ℝ) (d m : ℕ) :
    0 ≤ logRoot d a b t u m ∧ logRoot d a b t u m ≤ 1 ∧
    logRoot d a b t u m ^ (2^(d+1)) = logMoment d a b t u m := by
  obtain ⟨h,h'⟩ := logMoment_bounds ha hu t d m
  exact ⟨rpow_nonneg h _,rpow_le_one h h' (by positivity),rpow_inv_natCast_pow h (by positivity)⟩

theorem logMoment_le_root (ha : Forms a b) (hu : 2*shiftRadius (beta a b) ≤ u)
    (t : Fin k → ℝ) (d m : ℕ) :
    logMoment d a b t u m ≤ logRoot d a b t u m := by
  obtain ⟨h,h',e⟩ := logRoot_bounds ha hu t d m
  rw [← e]
  exact pow_le_of_le_one h h' (by positivity)

theorem sampled_log_grid (φ : ℝ → ℝ) (hn : 0 < N) (u m j : ℕ) (hj : j < N*m) :
    sampledWave N φ (N*u+j) = unitPhase φ u m (j/(↑(N*m):ℝ)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  rw [sampledWave,unitPhase]
  congr 1
  push_cast
  field_simp

theorem sampled_log_limit (ha : Forms a b) (hu : 2*shiftRadius (beta a b) ≤ u)
    (hm : 0 < m) (t : Fin k → ℝ) (d : ℕ) :
    Tendsto (fun N : ℕ => blockGowers (d+1) (sampledWave N (logPhase a b t)) (N*u) (N*m))
      atTop (𝓝 (logRoot d a b t u m)) := by
  have hn : Tendsto (fun N : ℕ => N*m) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i hm) tendsto_id
  have hh := real_grid_constant (V:=fun N => sampledWave N (logPhase a b t))
    (a:=fun N => N*u) hn (logUnit_bound _ _ _ _ _) (logUnit_cont ha hu t m)
    ((eventually_gt_atTop 0).mono fun i hi => sampled_log_grid _ hi u m) d
  have h := hh.rpow_const (Or.inr (by positivity : 0 ≤ (((2^(d+1):ℕ):ℝ)⁻¹)))
  simp only [pow_rpow_inv_natCast (blockGowers_nonneg _ _ _ _) (by positivity :
    (2:ℕ)^(d+1) ≠ 0)] at h
  exact h

theorem sampled_log_all (ha : Forms a b) (hx : 2*shiftRadius (beta a b) ≤ X)
    (t : Fin k → ℝ) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ u m : ℕ, 0 < m → Ico u (u+m) ⊆ closedDyad X →
      δ < logRoot d a b t u m →
        δ/2 < blockGowers (d+1) (sampledWave N (logPhase a b t)) (N*u) (N*m) := by
  have hX : 0 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  let P := fun N u m => 0 < m → Ico u (u+m) ⊆ closedDyad X → δ < logRoot d a b t u m →
    δ/2 < blockGowers (d+1) (sampledWave N (logPhase a b t)) (N*u) (N*m)
  have he : ∀ᶠ N in atTop, ∀ u ∈ closedDyad X, ∀ m ∈ range (dyadSize X+1), P N u m := by
    refine (eventually_all_finset _).mpr fun u hu => (eventually_all_finset _).mpr fun m _ => ?_
    by_cases h : 0 < m ∧ δ < logRoot d a b t u m
    · have hh := sampled_log_limit ha (hx.trans (((closedDyad_inScale hX).2 u hu).1)) h.1 t d
      exact (hh.eventually (lt_mem_nhds ((half_lt_self hδ).trans h.2))).mono fun _ hi _ _ _ => hi
    exact Eventually.of_forall fun _ hm _ hg => (h ⟨hm,hg⟩).elim
  filter_upwards [he] with N h u m hm hi
  have ht : m ≤ dyadSize X := by simpa [dyadSize] using card_le_card hi
  exact h u (hi (mem_Ico.mpr ⟨le_rfl,by omega⟩)) m (mem_range.mpr (by omega)) hm hi

def cellMean (N : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  (∑ x ∈ Ico (N*n) (N*(n+1)), f x) / N

theorem cellMean_sum (N : ℕ) (f : ℕ → ℝ) {u v : ℕ} (h : u ≤ v) :
    ∑ n ∈ Ico u v, cellMean N f n = (∑ x ∈ Ico (N*u) (N*v), f x) / N := by
  induction v,h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    rw [sum_Ico_succ_top h,ih,cellMean,← add_div,
      sum_Ico_consecutive f (Nat.mul_le_mul_left N h) (Nat.mul_le_mul_left N v.le_succ)]

theorem cellMean_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (N n : ℕ) :
    0 ≤ cellMean N f n :=
  div_nonneg (sum_nonneg fun _ _ => hf _) (Nat.cast_nonneg _)

theorem cellMean_disk {f : ℕ → ℝ} (hf : ∀ n, f n ≤ 1) (hn : 0 < N) (n : ℕ) :
    cellMean N f n ≤ 1 := by
  rw [cellMean,div_le_one (by positivity : 0 < (N:ℝ))]
  exact (sum_le_sum fun i _ => hf i).trans_eq (by simp [Nat.mul_add])

theorem cellMean_dyad {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hb : ∀ n, f n ≤ 1)
    (hn : 0 < N) (hX : 4 ≤ X) :
    ∑ n ∈ closedDyad X, cellMean N f n ≤ (∑ x ∈ closedDyad (X*N), f x) / N + 1 := by
  have hx : 0 ≤ X := by linarith
  have he : ⌈X⌉₊ ≤ ⌊2*X⌋₊ := Nat.ceil_le.mpr (by
    have := Nat.lt_floor_add_one (2*X)
    linarith)
  have hs : Ico (N * ⌈X⌉₊) (N * ⌊2*X⌋₊) ⊆ closedDyad (X*N) := by
    intro n h
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_,Nat.le_floor ?_⟩
    · apply le_trans _ (Nat.cast_le.mpr h₁)
      rw [Nat.cast_mul,mul_comm X]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil X) (Nat.cast_nonneg _)
    · apply le_trans (Nat.cast_le.mpr h₂.le)
      rw [Nat.cast_mul,mul_comm (N:ℝ),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
  have hd : closedDyad X = Ico ⌈X⌉₊ (⌊2*X⌋₊+1) := by
    ext n
    simp [closedDyad]
  rw [hd,sum_Ico_succ_top he,cellMean_sum _ _ he]
  exact add_le_add (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hs fun n _ _ => hf n) (Nat.cast_nonneg _))
    (cellMean_disk hb hn _)

end
end AffineElliott
end
