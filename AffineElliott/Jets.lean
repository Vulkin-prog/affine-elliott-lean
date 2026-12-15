module

public import AffineElliott.Cells
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Derivative bounds on intervals under finite differences -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {I : Finset ℕ} {X x y L U V : ℝ} {d h : ℕ} {φ f g : ℝ → ℝ}

def Differentiates (I : Finset ℕ) (f g : ℝ → ℝ) :=
  ∀ x, Cells I x → HasDerivAt f (g x) x

def forward (φ : ℝ → ℝ) (h : ℕ) (x : ℝ) := φ (x+h) - φ x

theorem wave_forward (φ : ℝ → ℝ) (h : ℕ) (x : ℝ) :
    wave (forward φ h) x = wave φ (x+h) * conj (wave φ x) := by
  simp only [wave,forward,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem wave_diff (φ : ℝ → ℝ) (x y : ℝ) :
    ‖wave φ y - wave φ x‖ ≤ |φ y - φ x| := by
  have h : wave φ y - wave φ x = (Complex.exp (Complex.I * ↑(φ y - φ x)) - 1) * wave φ x := by
    rw [sub_mul,one_mul,wave,wave,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h,norm_mul,wave_norm,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem hasDerivAt_wave (hf : HasDerivAt φ (f x) x) :
    HasDerivAt (wave φ) (wave φ x * (↑(f x) * Complex.I)) x :=
  (hf.ofReal_comp.mul_const Complex.I).cexp

theorem Differentiates.forward (hf : Differentiates I φ f) (h : ℕ) :
    Differentiates (overlap I h) (forward φ h) (forward f h) := by
  intro x hx
  obtain ⟨h₀,h₁⟩ := overlap_cells hx
  exact ((hf _ h₁).comp_add_const x (h:ℝ)).sub (hf _ h₀)

theorem Differentiates.between (hf : Differentiates I φ f) (hi : InScale X I)
    (hx : Cells I x) (hy : Cells I y) (h : x ≤ y) :
    ∃ t, Cells I t ∧ φ y - φ x = f t * (y-x) := by
  rcases h.eq_or_lt with rfl|hh
  · exact ⟨_,hx,by simp⟩
  have hd (t) (ht : t ∈ Set.Icc x y) := hf _ (hi.cells_between hx hy ht.1 ht.2)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope φ f hh
    (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun t ht => hd _ ⟨ht.1.le,ht.2.le⟩)
  exact ⟨_,hi.cells_between hx hy ht.1.le ht.2.le,((eq_div_iff (sub_pos.mpr hh).ne').mp he).symm⟩

theorem Differentiates.wave_bound (hf : Differentiates I φ f) (hi : InScale X I)
    (hu : ∀ t, Cells I t → |f t| ≤ U) (hx : Cells I x) (hy : Cells I y) (h : x ≤ y) :
    ‖wave φ y - wave φ x‖ ≤ U*(y-x) := by
  obtain ⟨t,ht,he⟩ := hf.between hi hx hy h
  apply (wave_diff _ _ _).trans
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_mul_of_nonneg_right (hu t ht) (sub_nonneg.mpr h)

/-- With d differences left to take, control derivatives d+1 and d+2. -/
def Jet (I : Finset ℕ) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, L, U, V => ∃ f g, Differentiates I φ f ∧ Differentiates I f g ∧
      ∀ x, Cells I x → ContinuousAt g x ∧ L ≤ |f x| ∧ |f x| ≤ U ∧ |g x| ≤ V
  | d+1, L, U, V => ∃ f, Differentiates I φ f ∧ Jet I f d L U V

theorem Jet.difference (hi : InScale X I) (hφ : Jet I φ (d+1) L U V) (h : ℕ) :
    Jet (overlap I h) (forward φ h) d (L*h) (U*h) (V*h) := by
  induction d generalizing φ with
  | zero =>
    rw [Jet] at hφ
    obtain ⟨f,hf,hs⟩ := hφ
    rw [Jet] at hs ⊢
    obtain ⟨g,u,hg,hu,he⟩ := hs
    refine ⟨_,_,hf.forward h,hg.forward h,?_⟩
    intro x hx
    obtain ⟨l,r⟩ := overlap_cells hx
    have hl : x ≤ x+h := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨t,ht,et⟩ := hg.between hi l r hl
    obtain ⟨s,hs,es⟩ := hu.between hi l r hl
    have hc := (hu.forward h x hx).continuousAt
    refine ⟨hc,?_⟩
    simp only [forward,et,es,add_sub_cancel_left,abs_mul,Nat.abs_cast]
    exact ⟨mul_le_mul_of_nonneg_right (he _ ht).2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ ht).2.2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ hs).2.2.2 (by positivity)⟩
  | succ d ih =>
    rw [Jet] at hφ ⊢
    obtain ⟨f,hf,hs⟩ := hφ
    exact ⟨_,hf.forward h,ih hs⟩

end
end AffineElliott
end
