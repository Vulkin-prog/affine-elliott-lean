module

public import AffineElliott.Slices

/-! # Uniform residue estimates from fixed real cutoffs along arbitrary scales -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Unnormalized o(X) along a sequence. -/
def negligible {E : Type*} [NormedAddCommGroup E] (X : ℕ → ℝ) (F : ℕ → E) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ‖F l‖ ≤ ε * X l

variable {E : Type*} [NormedAddCommGroup E] {X : ℕ → ℝ}

theorem negligible_zero (hX : Tendsto X atTop atTop) : negligible X (fun _ => (0:E)) := by
  intro ε hε
  filter_upwards [hX.eventually_ge_atTop 0] with l hl
  rw [norm_zero]
  exact mul_nonneg hε.le hl

theorem negligible_add {F G : ℕ → E} (hf : negligible X F) (hg : negligible X G) :
    negligible X (fun l => F l + G l) := by
  intro ε hε
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with l h₁ h₂
  exact (norm_add_le _ _).trans (by linarith)

theorem negligible_sum {ι : Type*} (hX : Tendsto X atTop atTop) (J : Finset ι)
    (f : ι → ℕ → E) (hf : ∀ i ∈ J, negligible X (f i)) :
    negligible X (fun l => ∑ i ∈ J, f i l) := by
  induction J using Finset.induction_on with
  | empty => simpa using (negligible_zero (E:=E) hX)
  | @insert i J hi ih =>
    rw [forall_mem_insert] at hf
    simp_rw [sum_insert hi]
    exact negligible_add hf.1 (ih hf.2)

theorem negligible_mul {F : ℕ → ℝ} (c : ℝ) (hf : negligible X F)
    (hX : Tendsto X atTop atTop) : negligible X (fun l => c * F l) := by
  intro ε hε
  filter_upwards [hf (ε / (‖c‖+1)) (by positivity),hX.eventually_ge_atTop 0] with l hl hxl
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left hl (norm_nonneg c)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hxl
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem negligible_of_tendsto {f : ℕ → ℂ} (hX : Tendsto X atTop atTop)
    (hf : Tendsto (fun l => f l / (X l:ℂ)) atTop (𝓝 0)) : negligible X f := by
  intro ε hε
  filter_upwards [hX.eventually_gt_atTop 0,(Metric.tendsto_nhds.mp hf ε hε)] with l hl he
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le,div_lt_iff₀ hl] at he
  exact he.le

theorem negligible_limit {f : ℕ → ℂ} (hX : Tendsto X atTop atTop) (hf : negligible X f) :
    Tendsto (fun l => f l / (X l:ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hX.eventually_gt_atTop 0,hf (ε/2) (by positivity)] with l hl he
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le,div_lt_iff₀ hl]
  nlinarith

/-- Fixed nonnegative shift moments with independently chosen conjugations. -/
def mixedTerm (r : ℕ → ℂ) (J C : Finset ℕ) (x : ℕ) :=
  ∏ j ∈ J, if j ∈ C then conj (r (x+j)) else r (x+j)

/-- Only the u = 0, nonnegative-shift instances of (moment) in
Proposition 2.1. The conjugated coordinates are the elements of C. -/
def PrefixMoments (X : ℕ → ℝ) (r : ℕ → ℕ → ℂ) :=
  ∀ J : Finset ℕ, J.Nonempty → ∀ C : Finset ℕ, ∀ P : ℕ, 0 < P →
    ∀ a < P, ∀ t : ℝ, 0 < t →
      negligible X (fun l => ∑ x ∈ Ioc 0 ⌊t * X l⌋₊ with x % P = a, mixedTerm (r l) J C x)

theorem mixedTerm_bound {r : ℕ → ℂ} (hr : ∀ n, ‖r n‖ ≤ 1)
    (J C : Finset ℕ) (x : ℕ) : ‖mixedTerm r J C x‖ ≤ 1 := by
  rw [mixedTerm,norm_prod]
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro j _
  split
  · rw [RCLike.norm_conj]; exact hr _
  · exact hr _

theorem residue_increment {g : ℕ → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) (P a : ℕ) :
    ‖∑ x ∈ Ioc 0 n with x % P = a, g x‖ ≤
      ‖∑ x ∈ Ioc 0 m with x % P = a, g x‖ + ((n:ℝ)-m) := by
  let h := fun x => if x % P = a then g x else 0
  simp only [sum_filter]
  rw [← sum_Ioc_consecutive h (Nat.zero_le m) hmn]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  have hh : ∀ x ∈ Ioc m n, ‖h x‖ ≤ 1 := by
    intro x _
    unfold h
    split
    · exact hg _
    · simp
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hh).trans ?_)
  simp [nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hmn]

theorem pick_grid {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    {m T : ℕ} (hm : m ≤ T * ⌊x⌋₊) :
    ∃ j ≤ ⌊(T:ℝ) / δ⌋₊, ⌊(j * δ) * x⌋₊ ≤ m ∧
      (m:ℝ) - ⌊(j * δ) * x⌋₊ ≤ δ*x + 1 := by
  have hdx := mul_pos hδ hx
  let j := ⌊(m:ℝ)/(δ*x)⌋₊
  have h₁ : (j:ℝ) * (δ*x) ≤ m :=
    (le_div_iff₀ hdx).mp (Nat.floor_le (by positivity))
  have h₂ : (m:ℝ) < ((j:ℝ)+1)*(δ*x) :=
    (div_lt_iff₀ hdx).mp (Nat.lt_floor_add_one _)
  have h₃ : (m:ℝ) ≤ T*x := calc
    _ ≤ (T:ℝ) * (⌊x⌋₊:ℝ) := by exact_mod_cast hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by positivity)
  refine ⟨j,Nat.le_floor ((le_div_iff₀ hδ).mpr ?_),?_,?_⟩
  · apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc]
    exact h₁.trans h₃
  · rw [mul_assoc]
    exact (Nat.floor_mono h₁).trans_eq (Nat.floor_natCast _)
  · linarith [Nat.lt_floor_add_one ((j:ℝ)*δ*x)]

end
end AffineElliott
end
