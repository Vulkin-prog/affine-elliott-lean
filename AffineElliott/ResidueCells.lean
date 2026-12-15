module

public import AffineElliott.LocalGowers
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Residue class quadrature on a product of real lines -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3 MeasureTheory
open scoped BigOperators

variable {ι : Type} [Fintype ι] {q m : ℕ} [NeZero q]

/-- A mesh of width q/m. The offset selects the sample, not the tile. -/
def cellPoint (q m : ℕ) (r : ZMod q) (x : ℝ) : ℤ :=
  q * ⌊x/((q:ℝ)/m)⌋ + r.val

theorem cellPoint_mod (m : ℕ) (r : ZMod q) (x : ℝ) :
    (cellPoint q m r x : ZMod q) = r := by
  simp [cellPoint]

theorem cellPoint_eq (hm : 0 < m) (p : ℤ) (x : ℝ) :
    cellPoint q m (p : ZMod q) x = p ↔
    x ∈ Set.Ico (((p/(q:ℤ):ℤ):ℝ)*((q:ℝ)/m)) ((((p/(q:ℤ):ℤ):ℝ)+1)*((q:ℝ)/m)) := by
  have hq : 0 < q := NeZero.pos _
  have ht : 0 < (q:ℝ)/m := by positivity
  rw [cellPoint,ZMod.val_intCast,Set.mem_Ico,← le_div_iff₀ ht,← div_lt_iff₀ ht,← Int.floor_eq_iff]
  constructor
  · intro h
    apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity)
    exact add_right_cancel (h.trans (Int.mul_ediv_add_emod p q).symm)
  · intro h
    rw [h,Int.mul_ediv_add_emod]

theorem cellPoint_close (hm : 0 < m) (r : ZMod q) (x : ℝ) :
    |(cellPoint q m r x : ℝ)/m - x| ≤ (q:ℝ)/m := by
  have hq : 0 < q := NeZero.pos _
  have ht : 0 < (q:ℝ)/m := by positivity
  have hv : (r.val:ℝ) < q := by exact_mod_cast ZMod.val_lt r
  let z : ℤ := ⌊x/((q:ℝ)/m)⌋
  have hl : (z:ℝ)*((q:ℝ)/m) ≤ x := (le_div_iff₀ ht).mp (Int.floor_le _)
  have hu : x < ((z:ℝ)+1)*((q:ℝ)/m) := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
  have hr : (cellPoint q m r x : ℝ)/m = (z:ℝ)*((q:ℝ)/m) + r.val / (m:ℝ) := by
    simp only [cellPoint,Int.cast_add,Int.cast_mul,Int.cast_natCast,z]
    ring
  rw [hr,abs_le]
  constructor <;> linarith [show 0 ≤ (r.val:ℝ)/m by positivity,
    div_le_div_of_nonneg_right hv.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

def residuePoint (m : ℕ) (r : ι → ZMod q) (x : ι → ℝ) :=
  fun i => cellPoint q m (r i) (x i)

def residueTile (m : ℕ) (r : ι → ZMod q) (p : ι → ℤ) :=
  {x : ι → ℝ | residuePoint m r x = p}

omit [Fintype ι] in
theorem residueTile_self (hm : 0 < m) (p : ι → ℤ) :
    residueTile m (fun i => (p i : ZMod q)) p =
      Set.univ.pi (fun i => Set.Ico (((p i/(q:ℤ):ℤ):ℝ)*((q:ℝ)/m))
        ((((p i/(q:ℤ):ℤ):ℝ)+1)*((q:ℝ)/m))) := by
  ext x
  simp [residueTile,funext_iff,residuePoint,Set.mem_pi,cellPoint_eq hm]

omit [Fintype ι] in
theorem residueTile_other {r : ι → ZMod q} {p : ι → ℤ}
    (he : r ≠ fun i => (p i : ZMod q)) (m : ℕ) :
    residueTile m r p = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  apply he
  change residuePoint m r x = p at hx
  rw [← hx]
  exact funext fun i => (cellPoint_mod _ _ _).symm

theorem residueTile_meas (hm : 0 < m) (r : ι → ZMod q) (p : ι → ℤ) :
    MeasurableSet (residueTile m r p) := by
  by_cases h : r = fun i => (p i : ZMod q)
  · rw [h,residueTile_self hm]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [residueTile_other h]
  exact MeasurableSet.empty

theorem residueTile_finite (hm : 0 < m) (r : ι → ZMod q) (p : ι → ℤ) :
    volume (residueTile m r p) ≠ ⊤ := by
  by_cases h : r = fun i => (p i : ZMod q)
  · rw [h,residueTile_self hm,volume_pi_pi]
    simp only [Real.volume_Ico]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  simp [residueTile_other h]

theorem residueTile_volume (hm : 0 < m) (p : ι → ℤ) :
    volume.real (residueTile m (fun i => (p i : ZMod q)) p) =
      ((q:ℝ)/m)^Fintype.card ι := by
  rw [Measure.real,residueTile_self hm,Real.volume_pi_Ico_toReal (fun i => by
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))]
  simp only [add_mul,one_mul,add_sub_cancel_left,prod_const,card_univ]

variable {A : Type} [Fintype A]

omit [NeZero q] in
theorem residue_expand (m : ℕ) (r : ι → ZMod q) {p : A → ι → ℤ}
    (hp : Function.Injective p) {g : (ι → ℤ) → ℂ}
    (hg : ∀ z, g z ≠ 0 → ∃ a, p a = z) :
    (fun x => g (residuePoint m r x)) = fun x =>
      ∑ a, (residueTile m r (p a)).indicator (fun _ => g (p a)) x := by
  funext x
  by_cases h : ∃ a, p a = residuePoint m r x
  · obtain ⟨a,ha⟩ := h
    rw [sum_eq_single a]
    · rw [Set.indicator_of_mem (show x ∈ residueTile m r (p a) from ha.symm),ha]
    · intro b _ hb
      exact Set.indicator_of_notMem (fun h' => hb (hp
        ((show residuePoint m r x = p b from h').symm.trans ha.symm))) _
    simp
  have hz : g (residuePoint m r x) = 0 := by_contra fun e => h (hg _ e)
  rw [hz]
  exact (sum_eq_zero fun a _ => Set.indicator_of_notMem
    (fun h' => h ⟨a,(show residuePoint m r x = p a from h').symm⟩) _).symm

theorem tile_integrable (hm : 0 < m) (r : ι → ZMod q) (p : ι → ℤ) (z : ℂ) :
    Integrable ((residueTile m r p).indicator (fun _ => z)) :=
  (integrable_indicator_iff (residueTile_meas hm r p)).mpr
    (integrableOn_const (residueTile_finite hm r p))

theorem residue_integrable (hm : 0 < m) (r : ι → ZMod q) {p : A → ι → ℤ}
    (hp : Function.Injective p) {g : (ι → ℤ) → ℂ}
    (hg : ∀ z, g z ≠ 0 → ∃ a, p a = z) :
    Integrable (fun x => g (residuePoint m r x)) := by
  rw [residue_expand m r hp hg]
  exact integrable_finsetSum _ fun _ _ => tile_integrable hm _ _ _

theorem residue_quadrature [DecidableEq ι] (q : ℕ) [NeZero q] (hm : 0 < m) {p : A → ι → ℤ}
    (hp : Function.Injective p) {g : (ι → ℤ) → ℂ}
    (hg : ∀ z, g z ≠ 0 → ∃ a, p a = z) :
    (∑ r : ι → ZMod q, ∫ x, g (residuePoint m r x)) =
      (((q:ℂ)/m)^Fintype.card ι) * ∑ a, g (p a) := by
  simp_rw [residue_expand m _ hp hg]
  have hi (r : ι → ZMod q) :
      (∫ x, ∑ a, (residueTile m r (p a)).indicator (fun _ => g (p a)) x) =
        ∑ a, volume.real (residueTile m r (p a)) • g (p a) := by
    rw [integral_finsetSum _ (fun _ _ => tile_integrable hm _ _ _)]
    exact sum_congr rfl fun _ _ => integral_indicator_const _ (residueTile_meas hm r _)
  simp_rw [hi]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (fun i => (p a i : ZMod q))]
  · rw [residueTile_volume hm,Complex.real_smul]
    push_cast
    rfl
  · intro r _ hr
    simp [residueTile_other hr]
  simp

end
end AffineElliott
end
