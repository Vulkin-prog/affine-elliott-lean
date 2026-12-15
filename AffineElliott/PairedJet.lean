module

public import AffineElliott.FrequencyRanges
public import AffineElliott.LocalMass

/-! # Passing derivative bounds to paired translates on a trimmed interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X x y L U V : ℝ} {I : Finset ℕ} {d u v R P : ℕ} {φ f : ℝ → ℝ}

def twoStep (u v : ℕ) (φ : ℝ → ℝ) (x : ℝ) := φ (x+u) - φ (x+v)

theorem wave_twoStep (u v : ℕ) (φ : ℝ → ℝ) (x : ℝ) :
    wave (twoStep u v φ) x = wave φ (x+u) * conj (wave φ (x+v)) := by
  simp only [wave,twoStep,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem Cells.add_of_overlap (hi : InScale X I) (hx : Cells (overlap I R) x) (hu : u ≤ R) :
    Cells I (x+u) := by
  obtain ⟨h₁,h₂⟩ := overlap_cells hx
  exact hi.cells_between h₁ h₂ (by simp) (by gcongr)

theorem Differentiates.pair (hf : Differentiates I φ f) (hi : InScale X I) (hu : u ≤ R) (hv : v ≤ R) :
    Differentiates (overlap I R) (twoStep u v φ) (twoStep u v f) := by
  intro x hx
  exact ((hf _ (hx.add_of_overlap hi hu)).comp_add_const x (u:ℝ)).sub
    ((hf _ (hx.add_of_overlap hi hv)).comp_add_const x (v:ℝ))

theorem Differentiates.pair_value (hf : Differentiates I φ f) (hi : InScale X I)
    (hx : Cells (overlap I R) x) (hu : u ≤ R) (hv : v ≤ R) :
    ∃ t, Cells I t ∧ |twoStep u v φ x| = |f t| * |(u:ℝ)-v| := by
  have hh := hx.add_of_overlap hi hu
  have hh' := hx.add_of_overlap hi hv
  rcases le_total u v with h|h
  · obtain ⟨t,ht,he⟩ := hf.between hi hh hh' (by gcongr)
    refine ⟨t,ht,?_⟩
    rw [twoStep,abs_sub_comm,he,abs_mul,add_sub_add_left_eq_sub,abs_sub_comm (v:ℝ)]
  obtain ⟨t,ht,he⟩ := hf.between hi hh' hh (by gcongr)
  refine ⟨t,ht,?_⟩
  rw [twoStep,he,abs_mul,add_sub_add_left_eq_sub]

theorem Jet.pair (hi : InScale X I) (hφ : Jet I φ (d+1) L U V) (hu : u ≤ R) (hv : v ≤ R) :
    Jet (overlap I R) (twoStep u v φ) d
      (L*|(u:ℝ)-v|) (U*|(u:ℝ)-v|) (V*|(u:ℝ)-v|) := by
  induction d generalizing φ with
  | zero =>
    rw [Jet] at hφ
    obtain ⟨f,hf,hs⟩ := hφ
    rw [Jet] at hs ⊢
    obtain ⟨g,w,hg,hw,he⟩ := hs
    refine ⟨_,_,hf.pair hi hu hv,hg.pair hi hu hv,?_⟩
    intro x hx
    obtain ⟨t,ht,et⟩ := hg.pair_value hi hx hu hv
    obtain ⟨r,hr,er⟩ := hw.pair_value hi hx hu hv
    refine ⟨(hw.pair hi hu hv x hx).continuousAt,?_⟩
    rw [et,er]
    exact ⟨mul_le_mul_of_nonneg_right (he _ ht).2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ ht).2.2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ hr).2.2.2 (by positivity)⟩
  | succ d ih =>
    rw [Jet] at hφ ⊢
    obtain ⟨f,hf,hs⟩ := hφ
    exact ⟨_,hf.pair hi hu hv,ih hs⟩

theorem pairShift_weight {B : Type*} (a : B → ℕ) {w : ℕ → ℂ} (hw : Weight P w) (i j : B) :
    Weight P (pairShift a w i j) := by
  constructor
  · intro n
    rw [pairShift,pairShift,add_right_comm n P,add_right_comm n P,
      hw.1,hw.1]
  exact fun x => (pairShift_bound a hw.2 i j x).trans_eq (one_mul _)

theorem pairShift_wave {B : Type*} (a : B → ℕ) (w : ℕ → ℂ) (φ : ℝ → ℝ) (i j : B) :
    pairShift a (fun n => w n * wave φ n) i j =
      fun n => pairShift a w i j n * wave (twoStep (a i) (a j) φ) n := by
  funext n
  simp only [pairShift, Nat.cast_add, wave_twoStep, ← starRingEnd_apply, map_mul]
  ring

theorem trim_sum (hi : InScale X I) (R : ℕ) (p : ℕ → ℝ) (hp : ∀ x, p x ≤ 1) :
    ∑ n ∈ I, p n ≤ (∑ n ∈ overlap I R, p n) + R := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h,overlap]
  obtain ⟨a,b,_,rfl⟩ := hi.endpoints h
  have hh : Ico a b \ overlap (Ico a b) R ⊆ Ico (b-R) b := by
    intro n hn
    simp only [Finset.mem_sdiff,overlap,mem_filter,mem_Ico] at hn
    rw [mem_Ico]
    omega
  have hc := card_le_card hh
  rw [Nat.card_Ico] at hc
  have hr : (Ico a b \ overlap (Ico a b) R).card ≤ R := by omega
  conv_lhs => rw [← sum_sdiff (show overlap (Ico a b) R ⊆ Ico a b from filter_subset _ _),add_comm]
  apply add_le_add le_rfl
  exact (sum_le_card_nsmul _ _ 1 (fun x _ => hp x)).trans (by simpa using Nat.cast_le (α:=ℝ) |>.mpr hr)

variable {k : ℕ} {T B C : ℝ} {w : ℕ → ℂ}

def scaledJet (I : Finset ℕ) (φ : ℝ → ℝ) (k d : ℕ) (X T B C : ℝ) :=
  Jet I φ d (slopeFloor X T B k d) (C*B/X^(d+1)) (C*B/X^(d+2))

theorem scaledJet.pair (hi : InScale X I) (hφ : scaledJet I φ k (d+1) X T B C)
    (hu : u ≤ R) (hv : v ≤ R) :
    scaledJet (overlap I R) (twoStep u v φ) k d X T (B * (|(u:ℝ)-v| / X)) C := by
  have hs := Jet.pair hi hφ hu hv
  unfold scaledJet slopeFloor
  unfold slopeFloor at hs
  convert hs using 1 <;> rw [pow_succ _ (d+1)] <;> ring

theorem scaledJet.sum (hi : InScale X I) (h₀ : 1 ≤ X) (ht : 2 ≤ T)
    (hd : 0 < d) (hc₀ : 0 ≤ C) (hc : C ≤ T)
    (hx : T^(requiredPower k d) ≤ X) (hb : T^(switchPower k d) ≤ B)
    (hu : B ≤ X^d) (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hw : Weight P w)
    (hj : scaledJet I φ k d X T B C) :
    ‖∑ n ∈ I, w n * wave φ n‖ ≤ 9*X/T := by
  have hx₀ := zero_lt_one.trans_le h₀
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ := (by positivity : 0 < T^(switchPower k d)).trans_le hb
  obtain ⟨H,W,hW,hPW,hH,hHW,he⟩ := grid_choice hd hx₀ ht hP hp hb hu
  exact grid_cancellation hi h₀ hw hP hPW hW hHW ht₁ hH hj
    (by unfold slopeFloor; positivity) (by positivity) (by positivity) (tuned_grid ht hp hc hx he)

end
end AffineElliott
end
