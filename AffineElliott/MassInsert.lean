module

public import AffineElliott.Model
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.List.Sort

/-! # Nonexpansive insertion into a decreasing mass partition -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- The ambient real ℓ¹ space, indexed starting at zero. -/
abbrev Profile := lp (fun _ : ℕ => ℝ) 1

theorem profile_norm (f : Profile) : ‖f‖ = ∑' n, |f n| := by
  simpa using lp.norm_eq_tsum_rpow (by simp) f

theorem profile_sum (f : Profile) : Summable (fun n => |f n|) := by
  simpa using (lp.memℓp f).summable (by simp)

theorem profile_partial (f : Profile) (n : ℕ) : ∑ i ∈ range n, |f i| ≤ ‖f‖ := by
  rw [profile_norm]
  exact (profile_sum f).sum_le_tsum _ (fun _ _ => abs_nonneg _)

theorem profile_mono_dist {f g : Profile} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    dist g f = ‖g‖ - ‖f‖ := by
  rw [dist_eq_norm, profile_norm, profile_norm, profile_norm,
    ← (profile_sum g).tsum_sub (profile_sum f)]
  exact tsum_congr fun i => by
    change |g i - f i| = |g i| - |f i|
    rw [abs_of_nonneg (sub_nonneg.mpr (h i)), abs_of_nonneg ((hf i).trans (h i)),
      abs_of_nonneg (hf i)]

theorem profile_coord (f g : Profile) (n : ℕ) : |f n - g n| ≤ dist f g := by
  rw [dist_eq_norm]
  exact lp.norm_apply_le_norm (by simp) (f - g) n

def massCarry (x : ℝ) (f : Profile) : ℕ → ℝ
  | 0 => x
  | n+1 => min (massCarry x f n) (f n)

def massOut (x : ℝ) (f : Profile) (n : ℕ) : ℝ := max (massCarry x f n) (f n)

theorem comparator_dist (a b c d : ℝ) :
    |max a b - max c d| + |min a b - min c d| ≤ |a-c| + |b-d| := by
  simp only [abs_eq_max_neg, max_def, min_def]
  grind

theorem mass_step (x y : ℝ) (f g : Profile) (n : ℕ) :
    ∑ i ∈ range n, |massOut x f i - massOut y g i| + |massCarry x f n - massCarry y g n|
    ≤ |x-y| + ∑ i ∈ range n, |f i - g i| := by
  induction n with
  | zero => simp [massCarry]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, add_assoc, massCarry, massCarry]
    exact (add_le_add_right (comparator_dist _ _ _ _) _).trans
      (by rw [← add_assoc, ← add_assoc]; exact add_le_add_left ih _)

theorem mass_zero (n : ℕ) : massOut 0 0 n = 0 := by
  have h : massCarry 0 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [massCarry, ih]
  simp [massOut, h]

theorem mass_bound (x : ℝ) (f : Profile) (n : ℕ) :
    ∑ i ∈ range n, |massOut x f i| ≤ |x| + ‖f‖ := by
  have h := (le_add_of_nonneg_right (abs_nonneg _)).trans (mass_step x 0 f 0 n)
  simpa [mass_zero] using h.trans (add_le_add_right (profile_partial (f-0) n) |x-0|)

def insertMass (x : ℝ) (f : Profile) : Profile :=
  ⟨massOut x f, (memℓp_gen_iff (by simp)).mpr (by
    simpa using summable_of_sum_range_le (fun i => abs_nonneg (massOut x f i))
      (mass_bound x f))⟩

@[simp] theorem insertMass_zero : insertMass 0 0 = 0 := lp.ext (funext mass_zero)

theorem insertMass_norm (x : ℝ) (f : Profile) : ‖insertMass x f‖ ≤ |x| + ‖f‖ := by
  rw [profile_norm]
  exact Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (mass_bound x f)

theorem insertMass_dist (x y : ℝ) (f g : Profile) :
    dist (insertMass x f) (insertMass y g) ≤ |x-y| + dist f g := by
  rw [dist_eq_norm, dist_eq_norm, profile_norm]
  apply Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _)
  intro n
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((mass_step x y f g n).trans (add_le_add_right (profile_partial (f-g) n) _))

theorem insertMass_ge (x : ℝ) (f : Profile) (i : ℕ) : f i ≤ insertMass x f i :=
  le_max_right _ _

theorem insertMass_mono {x y : ℝ} {f g : Profile} (hx : x ≤ y) (h : ∀ n, f n ≤ g n) (i : ℕ) :
    insertMass x f i ≤ insertMass y g i := by
  have hc : massCarry x f i ≤ massCarry y g i := by
    induction i with
    | zero => exact hx
    | succ n ih => exact min_le_min ih (h n)
  exact max_le_max hc (h i)

theorem insertMass_smul {r : ℝ} (hr : 0 ≤ r) (x : ℝ) (f : Profile) :
    insertMass (r*x) (r • f) = r • insertMass x f := by
  refine lp.ext (funext fun i => ?_)
  have hc : massCarry (r*x) (r • f) i = r * massCarry x f i := by
    induction i with
    | zero => rfl
    | succ n ih =>
      rw [massCarry, massCarry, ih, mul_min_of_nonneg _ _ hr]
      rfl
  change max (massCarry (r*x) (r • f) i) (r*f i) = r * max (massCarry x f i) (f i)
  rw [hc, mul_max_of_nonneg _ _ hr]

end
end AffineElliott
end
