module

public import AffineElliott.NilSources
public import AffineElliott.LocalGowers

/-! # The interval supremum over polynomial nilsequences in Theorem 10.1 -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH Chowla
open Chowla.Direct (NativeWord NativeSource)
open Chowla.Wave (Source)
variable {j u h : ℕ} {q δ : ℝ} {X Y : ℕ → ℝ} {s : ℕ → Signal} {H : ℕ → ℕ}

def nilValue (σ : Signal) (h l r : ℕ) (w : ℤ → ℂ) :=
  ‖(∑ n ∈ Ico l r, @Signal.value σ n * w n) / (h:ℂ)‖

def nilValues (σ : Signal) (j : ℕ) (q : ℝ) (u h : ℕ) :=
  insert (0:ℝ) {v | ∃ l r : ℕ, u ≤ l ∧ l ≤ r ∧ r ≤ u+h ∧
    ∃ w : ℤ → ℂ, NativeWord j q w ∧ nilValue σ h l r w = v}

def nilMax (σ : Signal) (j : ℕ) (q : ℝ) (u h : ℕ) :=
  sSup (nilValues σ j q u h)

def nilAverage (σ : Signal) (j : ℕ) (q y : ℝ) (h : ℕ) :=
  (∑ u ∈ Ico ⌈y⌉₊ ⌈2*y⌉₊, nilMax σ j q u h) / y

theorem nil_bound (σ : Signal) (j : ℕ) (q : ℝ) (u h : ℕ) :
    ∀ v ∈ nilValues σ j q u h, v ≤ 1 := by
  rintro _ (rfl|⟨l,r,hl,_,hr,w,hw,rfl⟩)
  · exact zero_le_one
  by_cases hh : h = 0
  · simp [nilValue,hh]
  rw [nilValue,norm_div,Complex.norm_natCast,div_le_one (by positivity)]
  apply (norm_sum_le _ _).trans
  have hcard : (Ico l r).card ≤ h := by rw [Nat.card_Ico]; omega
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun n _ => ?_)).trans ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (@Signal.bound σ _)).trans (hw.bound _)
  simpa using (Nat.cast_le (α:=ℝ)).mpr hcard

theorem nil_nonneg (σ : Signal) (j : ℕ) (q : ℝ) (u h : ℕ) : 0 ≤ nilMax σ j q u h :=
  le_csSup ⟨1,nil_bound σ j q u h⟩ (Set.mem_insert ..)

theorem nil_test {w : ℤ → ℂ} (hw : NativeWord j q w) {l r : ℕ}
    (hl : u ≤ l) (hlr : l ≤ r) (hr : r ≤ u+h) (σ : Signal) :
    nilValue σ h l r w ≤ nilMax σ j q u h :=
  le_csSup ⟨1,nil_bound σ j q u h⟩ (Or.inr ⟨l,r,hl,hlr,hr,w,hw,rfl⟩)

theorem nil_majorant (σ : Signal) {A : Source} (hu : 0 < u) (hh : 0 < h)
    (hδ : 0 < δ) (ha : ∀ w, NativeWord j q w → ∃ v ∈ A.tests, ∀ n, ‖conj (w n) - v n‖ ≤ δ) :
    nilMax σ j q u h ≤ @Ladder.peak σ A.system u h / (h:ℝ) + δ := by
  let _ : Signal := σ
  have hp := Ladder.peak_nonneg A.system u h
  have hh' : 0 < (h:ℝ) := by positivity
  refine csSup_le ⟨0,Set.mem_insert ..⟩ ?_
  rintro _ (rfl|⟨l,r,hl,hlr,hr,w,hw,rfl⟩)
  · exact add_nonneg (div_nonneg hp hh'.le) hδ.le
  obtain ⟨v,hv,he⟩ := ha w hw
  have hc := Wave.peak_envelope A.system u h _ (A.mem_system (Source.mem_piece hv))
    (l-1) (r-1) (by omega) (by omega)
  rw [show Ioc (l-1) (r-1) = Ico l r by ext; simp; omega] at hc
  let F := fun n : ℕ => @Signal.value σ n * w n
  let G := fun n : ℕ => @Ladder.plain σ n * conj (v n)
  have h₁ : ‖∑ n ∈ Ico l r, G n‖ ≤ @Ladder.peak σ A.system u h := hc
  have h₂ : ‖∑ n ∈ Ico l r, F n - ∑ n ∈ Ico l r, G n‖ ≤ δ*h := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum (g:=fun _ => δ) fun n hn => ?_).trans ?_
    · have hn' : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
      simp only [F,G,Ladder.plain,signalAt,ite_eq_right hn',← mul_sub,norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (@Signal.bound σ _)).trans ?_
      simpa using (Complex.norm_conj (conj (w n) - v n)).trans_le (he n)
    rw [sum_const,nsmul_eq_mul,mul_comm δ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)) hδ.le
  rw [nilValue,norm_div,Complex.norm_natCast,div_le_iff₀ hh',add_mul,div_mul_cancel₀ _ hh'.ne',
    add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₂ h₁)

theorem real_starts {y : ℝ} (hy : 1 ≤ y) :
    ((Ico ⌈y⌉₊ ⌈2*y⌉₊).card:ℝ) ≤ 2*y := by
  have hh : ⌈y⌉₊ ≤ ⌈2*y⌉₊ := Nat.ceil_mono (by linarith)
  rw [Nat.card_Ico,Nat.cast_sub hh]
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*y),Nat.le_ceil y]

theorem nil_orthogonality (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) (hy : Comparable X Y)
    (hh : Tendsto H atTop atTop) (hle : ∀ᶠ i in atTop, (H i:ℝ) ≤ Y i)
    (hj : 1 ≤ j) (hq : 0 ≤ q) :
    Tendsto (fun i => nilAverage (s i) j q (Y i) (H i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A,⟨Q,hQ,hA⟩,ha⟩ := cover_native (j:=j) hq hδ
  have hd := decay_peak (sources_decay hGRH hj hQ hA) hs hy hh hle hδ
  filter_upwards [hd,(hy.large hs.1).eventually_ge_atTop 1,hh.eventually_gt_atTop 0]
    with i hi hi' hH
  have hY := zero_lt_one.trans_le hi'
  have hH' : 0 < (H i:ℝ) := by positivity
  rw [dist_zero_right,nilAverage,Real.norm_of_nonneg (div_nonneg
    (sum_nonneg fun _ _ => nil_nonneg ..) hY.le),div_lt_iff₀ hY]
  refine (sum_le_sum fun n hn => nil_majorant (s i)
    ((Nat.ceil_pos.mpr hY).trans_le (mem_Ico.mp hn).1) hH hδ ha).trans_lt ?_
  rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
  have h₁ := (div_le_iff₀ hH').mpr (hi.trans_eq (by ring : Y i * (H i:ℝ) * δ = Y i * δ * H i))
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_right (real_starts hi') hδ.le)).trans_lt
  unfold δ
  linarith [mul_pos hY hε]

end
end AffineElliott
end
