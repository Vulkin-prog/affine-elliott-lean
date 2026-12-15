module

public import AffineElliott.LatticeLine
public import Mathlib.NumberTheory.Bertrand

/-! # Scale bounds, null level sets and the field for the lattice estimate -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open OAI.Erdos3 Chowla.LinearForms
variable {ι J : Type} [Fintype ι] [Fintype J] {q H : ℕ} {B x : ℝ}
    {u w : ι → ℤ} {v d : J → ι → ℤ} {g : J → ℤ → ℂ} {f : (ι → ℤ) → ℂ}

open MeasureTheory

def form (u : ι → ℤ) (z : ι → ℝ) := (fun j => (u j:ℝ)) ⬝ᵥ z

theorem form_continuous (u : ι → ℤ) : Continuous (form u) := by
  unfold form dotProduct
  fun_prop

theorem form_scaled (u p : ι → ℤ) (x : ℝ) :
    form u (scaled x p) = (u ⬝ᵥ p:ℤ) / x := by
  simp only [form,dotProduct,scaled,Int.cast_sum,Int.cast_mul,sum_div,mul_div_assoc]

theorem coordinate (hu : u ≠ 0) : ∃ j, u j ≠ 0 := by
  by_contra! h
  exact hu (funext h)

theorem form_surj (hu : u ≠ 0) (t : ℝ) : ∃ z, form u z = t := by
  obtain ⟨j,hj⟩ := coordinate hu
  refine ⟨Pi.single j (t/(u j:ℝ)),?_⟩
  rw [form,dotProduct_single,mul_div_cancel₀ _ (by exact_mod_cast hj : (u j:ℝ) ≠ 0)]

theorem form_avoid (hu : u ≠ 0) (t : ℝ) : ∀ᵐ z, form u z ≠ t := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := form u
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  obtain ⟨p,hp⟩ := form_surj hu t
  let S := AffineSubspace.mk' p (LinearMap.ker L)
  have hS (z) : z ∈ S ↔ form u z = t := by
    simp only [S,AffineSubspace.mem_mk',vsub_eq_sub,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact (show L z = L p ↔ form u z = t by change form u z = form u p ↔ _; rw [hp])
  have hn : S ≠ ⊤ := by
    intro h
    obtain ⟨x,hx⟩ := form_surj hu (t+1)
    have he := (hS x).mp (by rw [h]; trivial)
    linarith
  rw [ae_iff]
  exact measure_mono_null (fun z hz => (hS z).mpr (not_not.mp hz))
    (Measure.addHaar_affineSubspace volume S hn)

def size (u : ι → ℤ) : ℝ := ∑ j, |(u j:ℝ)|

theorem size_nonneg (u : ι → ℤ) : 0 ≤ size u := sum_nonneg fun _ _ => abs_nonneg _

theorem form_bound (u : ι → ℤ) (z : ι → ℝ) : |form u z| ≤ size u * ‖z‖ := by
  rw [form,dotProduct,size,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)

theorem large_dot (v p : ι → ℤ) (hx : 0 < x) (hb : ‖scaled x p‖ ≤ B)
    (hq : 2 * (size v * B) * x < q) : 2*|v ⬝ᵥ p| < (q:ℤ) := by
  have he := (form_bound v (scaled x p)).trans (mul_le_mul_of_nonneg_left hb (size_nonneg v))
  rw [form_scaled,abs_div,abs_of_pos hx,div_le_iff₀ hx] at he
  have hh : 2*|((v ⬝ᵥ p:ℤ):ℝ)| < (q:ℝ) := by linarith
  exact_mod_cast hh

def Separates (u v : ι → ℤ) := ∃ e : ι → ℤ, u ⬝ᵥ e ≠ 0 ∧ v ⬝ᵥ e = 0

theorem period_direction (hu : u ≠ 0) {M : ℕ} (hM : 0 < M) :
    ∃ w : ι → ℤ, u ⬝ᵥ w ≠ 0 ∧ reduce M w = 0 := by
  obtain ⟨j,hj⟩ := coordinate hu
  refine ⟨Pi.single j (M:ℤ),?_,?_⟩
  · rw [dotProduct_single]
    exact mul_ne_zero hj (by positivity)
  ext k
  by_cases hk : k = j <;> simp [reduce,hk]

theorem prime_size (A : ℝ) (ha : 1 ≤ A) (hx : 1 ≤ x) :
    ∃ q : ℕ, q.Prime ∧ A*x < q ∧ (q:ℝ) ≤ (2*A+2)*x := by
  have hp := one_le_mul_of_one_le_of_one_le ha hx
  obtain ⟨q,hq,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈A*x⌉₊
    (Nat.ceil_pos.mpr (zero_lt_one.trans_le hp)).ne'
  refine ⟨q,hq,(Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr h₁),?_⟩
  have h : (q:ℝ) ≤ 2*⌈A*x⌉₊ := by exact_mod_cast h₂
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hp)]

theorem dominate (A : J → ℝ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, A j ≤ B := by
  refine ⟨1 + ∑ j, |A j|,le_add_of_nonneg_right (by positivity),fun j => ?_⟩
  exact (le_abs_self _).trans ((single_le_sum (f:=fun j => |A j|)
    (fun i _ => abs_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))

end Directions

end
end AffineElliott
end
