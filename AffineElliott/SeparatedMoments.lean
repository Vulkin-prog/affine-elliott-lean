module

public import AffineElliott.LocalGowers
public import AffineElliott.LocalLimit

/-! # Separated complex moments and stability under differencing -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Conjugation with an independent choice at each site. -/
def conjChoice (e : Bool) : ℂ →+* ℂ :=
  if e then starRingEnd ℂ else RingHom.id ℂ

@[simp] theorem conjChoice_false (z : ℂ) : conjChoice false z = z := rfl
@[simp] theorem conjChoice_true (z : ℂ) : conjChoice true z = conj z := rfl

@[simp] theorem conjChoice_norm (e : Bool) (z : ℂ) : ‖conjChoice e z‖ = ‖z‖ := by
  cases e <;> simp

theorem conjChoice_star (e : Bool) (z : ℂ) : conjChoice e (star z) = conjChoice (!e) z := by
  cases e <;> simp [← starRingEnd_apply]

def ShiftGap {ι : Type*} (D : ℕ) (v : ι → ℕ) :=
  ∀ i j, i ≠ j → v i + D ≤ v j ∨ v j + D ≤ v i

def shiftWord {ι : Type*} [Fintype ι] (v : ι → ℕ) (e : ι → Bool) (f : ℕ → ℂ) (x : ℕ) :=
  ∏ i, conjChoice (e i) (f (x+v i))

/-- The nonnegative shifts in the separated moment test, at one fixed
gap. All shifts and conjugations are fixed before taking the limit. -/
def SeparatedMoments (D : ℕ) (X : ℕ → ℝ) (V : ℕ → ℕ → ℂ) :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → ℕ), ShiftGap D v →
    ∀ e : ι → Bool, negligible X fun i =>
      ∑ x ∈ closedDyad (X i), shiftWord v e (V i) x

variable {D T : ℕ} {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ}

theorem SeparatedMoments.single (h : SeparatedMoments D X V) :
    negligible X (fun i => ∑ x ∈ closedDyad (X i), V i x) := by
  simpa [shiftWord] using h Unit (fun _ => 0) (by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim)
    (fun _ => false)

theorem ShiftGap.paired {ι : Type*} {v : ι → ℕ} (hv : ShiftGap T v)
    {a b : ℕ} (hab : a + D ≤ b ∨ b + D ≤ a) (ha : a+D ≤ T) (hb : b+D ≤ T) :
    ShiftGap D (fun w : ι × Bool => v w.1 + if w.2 then a else b) := by
  rintro ⟨i,u⟩ ⟨j,w⟩ he
  by_cases h : i = j
  · subst j
    cases u <;> cases w <;> simp at he ⊢ <;> omega
  · have := hv i j h
    cases u <;> cases w <;> simp <;> omega

theorem SeparatedMoments.paired (h : SeparatedMoments D X V)
    {B : Type*} (u : B → ℕ) (a b : B)
    (hab : u a + D ≤ u b ∨ u b + D ≤ u a) (ha : u a+D ≤ T) (hb : u b+D ≤ T) :
    SeparatedMoments T X (fun i => pairShift u (V i) a b) := by
  intro ι _ _ v hv e
  have hm := h (ι × Bool) _ (hv.paired hab ha hb)
    (fun w => if w.2 then e w.1 else !(e w.1))
  apply hm.congr
  refine Eventually.of_forall fun i => sum_congr rfl fun x _ => ?_
  simp only [shiftWord, Fintype.prod_prod_type, Fintype.prod_bool, Bool.false_eq_true,
    ↓reduceIte, pairShift, map_mul, conjChoice_star, add_assoc]

/-- The next digit spacing is h times the previous one. Distinct digits
then force disjoint translated copies even after restoring the old gap. -/
def digitStep (D h d : ℕ) (i : Fin h) := i.val * (D*h^d)

theorem digitStep_gap (D h d : ℕ) : ShiftGap (D*h^d) (digitStep D h d) := by
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij | hij
  · left
    simpa only [digitStep, add_mul, one_mul] using
      Nat.mul_le_mul_right (D*h^d) (show i.val+1 ≤ j.val from hij)
  · right
    simpa only [digitStep, add_mul, one_mul] using
      Nat.mul_le_mul_right (D*h^d) (show j.val+1 ≤ i.val from hij)

theorem digitStep_lt (D h d : ℕ) (i : Fin h) :
    digitStep D h d i + D*h^d ≤ D*h^(d+1) := by
  rw [digitStep, ← Nat.succ_mul, pow_succ, ← mul_assoc D, mul_comm (D*h^d)]
  exact Nat.mul_le_mul_right _ i.isLt

/-- Start with the smallest spacing and increase the gap for
successive paired differences. -/
theorem SeparatedMoments.digit {h d : ℕ} (hV : SeparatedMoments (D*h^d) X V)
    (a b : Fin h) (hab : a ≠ b) :
    SeparatedMoments (D*h^(d+1)) X (fun i => pairShift (digitStep D h d) (V i) a b) :=
  hV.paired _ a b (digitStep_gap D h d a b hab) (digitStep_lt D h d a) (digitStep_lt D h d b)

end
end AffineElliott
end
