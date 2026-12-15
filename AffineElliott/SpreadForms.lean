module

public import AffineElliott.SeparatedMoments
public import AffineElliott.MomentSize

/-! # Separated translates of a finite affine system -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M D t : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {ι : Type} [Fintype ι] {v : ι → ℕ}

def FormGap (a : Fin k → ℕ) (b : Fin k → ℤ) (D : ℕ) :=
  ∀ i j, |beta a b i - beta a b j| < (D:ℝ)

def formGap (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  ⌈2 * shiftRadius (beta a b)⌉₊+1

theorem formGap_spec (a : Fin k → ℕ) (b : Fin k → ℤ) : FormGap a b (formGap a b) := by
  intro i j
  apply (abs_sub _ _).trans_lt
  rw [formGap, Nat.cast_add, Nat.cast_one]
  linarith [shiftRadius_bound (beta a b) i, shiftRadius_bound (beta a b) j,
    Nat.le_ceil (2 * shiftRadius (beta a b))]

def spreadSlope (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ) (j : Fin t) :=
  a (g j).2

def spreadOffset (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ)
    (b : Fin k → ℤ) (v : ι → ℕ) (j : Fin t) :=
  (a (g j).2:ℤ) * v (g j).1 + b (g j).2

omit [Fintype ι] in
theorem spread_lin (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ)
    (b : Fin k → ℤ) (v : ι → ℕ) (j : Fin t) (x : ℕ) :
    lin (spreadSlope g a j) (spreadOffset g a b v j) x =
    lin (a (g j).2) (b (g j).2) (x+v (g j).1) := by
  simp only [lin, spreadSlope, spreadOffset, Nat.cast_add, mul_add, add_assoc]

omit [Fintype ι] in
theorem spread_beta (ha : Forms a b) (g : Fin t ≃ ι × Fin k) (v : ι → ℕ) (j : Fin t) :
    beta (spreadSlope g a) (spreadOffset g a b v) j =
    v (g j).1 + beta a b (g j).2 := by
  unfold beta spreadSlope spreadOffset
  push_cast
  rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (ha.2.1 _).ne')]

omit [Fintype ι] in
theorem spread_forms [Nonempty ι] (ha : Forms a b) (hg : FormGap a b D)
    (hv : ShiftGap D v) (g : Fin t ≃ ι × Fin k) :
    Forms (spreadSlope g a) (spreadOffset g a b v) := by
  have : NeZero k := ⟨ha.1.ne'⟩
  have ht : Nonempty (Fin t) := Nonempty.map g.symm inferInstance
  refine ⟨Fin.pos_iff_nonempty.mpr ht,fun j => ha.2.1 _,?_⟩
  intro i j he
  rw [spread_beta ha, spread_beta ha] at he
  have h : (g i).1 = (g j).1 := by
    by_contra h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hg (g i).2 (g j).2)
    rcases hv _ _ h with hv'|hv'
    · have hh : (v (g i).1:ℝ) + D ≤ v (g j).1 := by exact_mod_cast hv'
      linarith
    · have hh : (v (g j).1:ℝ) + D ≤ v (g i).1 := by exact_mod_cast hv'
      linarith
  rw [h] at he
  exact g.injective (Prod.ext h (ha.2.2 (add_left_cancel he)))

def siteRow (a : Fin k → ℕ) (b : Fin k → ℤ) (F : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) := w n * ∏ j, F j (lin (a j) (b j) n)

theorem siteRow_bound {F : Fin k → ℕ → ℂ} {w : ℕ → ℂ}
    (a : Fin k → ℕ) (b : Fin k → ℤ) (hF : ∀ j n, ‖F j n‖ ≤ 1)
    (hw : Weight M w) (n : ℕ) : ‖siteRow a b F w n‖ ≤ 1 := by
  rw [siteRow,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
    (prod_unit_bound fun j _ => hF j _)

theorem shiftWord_weight {w : ℕ → ℂ} (hw : Weight M w) (v : ι → ℕ) (e : ι → Bool) :
    Weight M (shiftWord v e w) := by
  constructor
  · intro x
    refine prod_congr rfl fun j _ => ?_
    rw [add_right_comm, hw.1]
  · intro x
    exact prod_unit_bound fun j _ => (conjChoice_norm (e j) _).trans_le (hw.2 _)

theorem spread_product (g : Fin t ≃ ι × Fin k) (f : ι → Fin k → ℂ) :
    (∏ j, f (g j).1 (g j).2) = ∏ l, ∏ j, f l j :=
  (Equiv.prod_comp g (fun z => f z.1 z.2)).trans (Fintype.prod_prod_type' f)

/-- One periodic factor per translate survives regardless of the choices
made for the input at that translate. -/
theorem spread_row (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (v : ι → ℕ) (e : ι → Bool) (F : ι → Fin k → ℕ → ℂ) (w : ℕ → ℂ) (x : ℕ) :
    (∏ l, conjChoice (e l) (siteRow a b (F l) w (x+v l))) =
    siteRow (spreadSlope g a) (spreadOffset g a b v)
      (fun j n => conjChoice (e (g j).1) (F (g j).1 (g j).2 n)) (shiftWord v e w) x := by
  simp only [siteRow, shiftWord, map_mul, map_prod, prod_mul_distrib, spread_lin]
  rw [spread_product g (fun l j => conjChoice (e l) (F l j (lin (a j) (b j) (x+v l))))]

theorem shiftWord_joint (g : Fin t ≃ ι × Fin k) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (v : ι → ℕ) (e : ι → Bool) (F : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (I : Finset ℕ) :
    (∑ x ∈ I, shiftWord v e (siteRow a b F w) x) =
    joint (spreadSlope g a) (spreadOffset g a b v)
      (fun j n => conjChoice (e (g j).1) (F (g j).2 n)) (shiftWord v e w) I :=
  sum_congr rfl fun x _ => spread_row g a b v e (fun _ => F) w x

end
end AffineElliott
end
