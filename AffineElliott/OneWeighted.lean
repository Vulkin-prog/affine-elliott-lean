module

public import AffineElliott.StretchAffine
public import AffineElliott.OneSite

/-! # The one-site estimate with an arbitrary bounded periodic weight -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
namespace Stretch
variable {a l m t d M : ℕ} {b : ℤ} {f w : ℕ → ℂ}
variable {c C δ : ℝ}

theorem weighted (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 < M)
    (d : ℕ) (K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ (X : ℝ) (s : GeneralSite) (o : Option Candidate),
      A ≤ s.cutoff → s.cutoff ≤ X → SingleChoice s.f s.cutoff A K o →
      ∀ l m : ℕ, 0 < l → (l:ℝ)+m ≤ C*X → c*X ≤ m →
      ∀ w, Weight M w → blockGowers (d+1) (periodic (s.testOne X o) w) l m < δ := by
  obtain ⟨Q,hQ,h⟩ := FH.finite hM 0 d (C/c) hδ
  obtain ⟨T,hT,ht⟩ := large_prefix C
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hm : (0:ℝ) < Q*M := by positivity
  let ε := (Q:ℝ)⁻¹*c / (Q*M)
  have he : 0 < ε := by unfold ε;positivity
  have h₀ := general_quiet K (Q:=Q*M) hT he
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((slowSplit_grows.eventually_ge_atTop Q).and
    (tendsto_log_atTop.eventually_ge_atTop 1))
  filter_upwards [h₀,eventually_ge_atTop Y,eventually_ge_atTop (Q/c),eventually_ge_atTop 1]
    with A h₁ h₂ h₃ h₄ X s o hy hX hs l m hl hm' hc' w hw
  have hx := h₄.trans (hy.trans hX)
  have hx' := zero_lt_one.trans_le hx
  obtain ⟨hz,hy'⟩ := hY _ (h₂.trans hy)
  have hsplit := slow_split_le hy' (zero_lt_one.trans_le (h₄.trans hy))
  have hm'' : Q ≤ m := Nat.cast_le.mp (((div_le_iff₀' hc).mp
    (h₃.trans (hy.trans hX))).trans hc')
  have hr : (l:ℝ)+m ≤ C/c*m := hm'.trans (by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm X]
    exact mul_le_mul_of_nonneg_left hc' hC)
  have ht' : l+m ≤ T*⌊X⌋₊ := Nat.cast_le (α:=ℝ) |>.mp <| by rw [Nat.cast_add];exact hm'.trans (ht X hx)
  have hb (n) (hn : 0 < n) : ‖periodic (s.testOne X o) w n‖ ≤ 1 := by
    rw [periodic,norm_mul]
    exact disk_weight_mul (s.testOne_bound hx' hsplit o n hn) (norm_nonneg _) (hw.2 _)
  by_contra! hg
  obtain ⟨q,hq,hq',hn⟩ := h l m hl hm'' hr _ hb
    (fun p hp hp' _ he => rule hp' hw (s.testOne_rule X o hsplit hp
      ((Nat.cast_le.mpr he).trans hz))) hg
  have hw' := h₁ X s o hy hX hs l m hl ht' (q*M)
    (mem_Ioc.mpr ⟨Nat.mul_pos hq hM,Nat.mul_le_mul_right _ hq'⟩)
  apply hn
  intro a b ha hb hb' t ht
  refine (quiet hq hM hw hw' _ _ ha hb hb' t ht).trans ?_
  rw [Nat.cast_mul]
  calc
    _ ≤ ((Q:ℝ)*M)*(ε*X) := by gcongr
    _ = (Q:ℝ)⁻¹*(c*X) := by rw [← mul_assoc,show (Q:ℝ)*M*ε = (Q:ℝ)⁻¹*c from
      mul_div_cancel₀ _ hm.ne',mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by positivity)

/-- Uniform power bounds for the image of every prefix, including short ones. -/
theorem front_mass (h : ∀ n, ‖f n‖ ≤ 1) (d : ℕ) (l t : ℕ) (ht : t ≤ m) (hm : 0 < m) :
    blockDensity d * blockGowers (d+1) (front l t f) l m ^ (2^(d+1)) * (m:ℝ) ≤ t := by
  have hb (n) : ‖front l t f n‖ ≤ 1 := by unfold front;split;exact h _;simp
  apply (blockGowers_mass d hb l m hm).trans
  have hi : Ico l (l+t) ⊆ Ico l (l+m) := Ico_subset_Ico le_rfl (by omega)
  rw [← sum_subset hi]
  · simpa [nsmul_eq_mul] using (sum_le_card_nsmul (Ico l (l+t))
      (fun x => ‖front l t f x‖^(2^(d+1))) 1
      (fun n _ => pow_le_one₀ (norm_nonneg _) (hb _)))
  intro n hn hn'
  have he : ¬n < l+t := fun h => hn' (mem_Ico.mpr ⟨(mem_Ico.mp hn).1,h⟩)
  simp [front,he]

end Stretch

end
end AffineElliott
end
