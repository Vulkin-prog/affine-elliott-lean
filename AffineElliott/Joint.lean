module

public import AffineElliott.Missing
public import AffineElliott.Sampling

/-! # Moving any specified site of an affine product to the front -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α : ℝ}

/-- The raw sum without placing structure on the site functions. -/
def joint (a : Fin k → ℕ) (b : Fin k → ℤ) (F : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (I : Finset ℕ) :=
  ∑ n ∈ I, w n * ∏ j, F j (lin (a j) (b j) n)

theorem Forms.cross (ha : Forms a b) {i j : Fin k} (h : i ≠ j) :
    (a i:ℤ)*b j ≠ a j*b i := by
  intro e
  apply h
  apply ha.2.2
  unfold beta
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (ha.2.1 i).ne')
    (Nat.cast_ne_zero.mpr (ha.2.1 j).ne'),mul_comm,mul_comm (b j:ℝ)]
  exact_mod_cast e.symm

theorem joint_anchor (j : Fin k) (a : Fin k → ℕ) (b : Fin k → ℤ) (F : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (I : Finset ℕ) {s : ℕ} (e : Fin s ≃ ↥(univ.erase j)) :
    joint a b F w I = anchoredSum (a j) (b j) (fun l => a (e l)) (fun l => b (e l))
      (F j) (fun l => F (e l)) w I := by
  refine sum_congr rfl fun n _ => ?_
  let g := fun i => F i (lin (a i) (b i) n)
  have h := (Equiv.prod_comp e (fun l => g l.val)).trans (prod_coe_sort _ g)
  change w n * ∏ i, g i = w n * g j * ∏ l, g (e l).val
  rw [h,← prod_erase_mul univ g (mem_univ j)]
  ring

/-- The sampling and the array arguments meet here. No moment condition
or specified rate for the fixed dilations is imposed at the other sites. -/
theorem joint_vanish (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    {F ω : ℕ → Fin k → ℕ → ℂ} (hF : ∀ i j n, ‖F i j n‖ ≤ 1)
    (hω : ∀ j, FixedDilations (fun i => F i j) (fun i => ω i j))
    (j : Fin k) (hm : PrefixMoments X (fun i => F i j)) :
    Tendsto (fun i => joint a b (F i) (w i) (I i) / (X i:ℂ)) atTop (𝓝 0) := by
  let e := (Fintype.equivFin ↥(univ.erase j)).symm
  simp_rw [joint_anchor j a b _ _ _ e]
  exact distinguished_sampling (ha.2.1 j) (fun l => ha.2.1 (e l))
    (fun l => ha.cross (Ne.symm (mem_erase.mp (e l).property).1)) hX hI hM hw
    (fun i => hF i j) hm (hω j) (fun i l => hF i (e l)) (fun l => hω (e l))

theorem PhaseSite.joint_eq (s : Fin k → PhaseSite) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (w : ℕ → ℂ) (I : Finset ℕ) :
    joint a b (fun j => (s j).value) w I =
    markedSum a b (fun j => (s j).f) (fun j => (s j).B) (fun j => (s j).cutoff) w I := rfl

end
end AffineElliott
end
