module

public import AffineElliott.OneResidues
public import AffineElliott.Comparable

/-! # An inverse theorem and replacement on all long windows for one arbitrary cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {c C δ K : ℝ}

theorem one_site_bound (hc : 0 < c) (hC : 0 ≤ C) (d : ℕ) (K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ (X : ℝ) (s : GeneralSite) (o : Option Candidate),
      A ≤ s.cutoff → s.cutoff ≤ X → SingleChoice s.f s.cutoff A K o →
      ∀ l m : ℕ, 0 < l → (l:ℝ)+m ≤ C*X → c*X ≤ m →
      blockGowers (d+1) (s.testOne X o) l m < δ := by
  obtain ⟨Q,hQ,h⟩ := FH.finite one_pos 0 d (C/c) hδ
  obtain ⟨T,hT,ht⟩ := large_prefix C
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have h₀ := general_quiet K (Q:=Q) hT (show 0 < (Q:ℝ)⁻¹*c by positivity)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((slowSplit_grows.eventually_ge_atTop Q).and
    (tendsto_log_atTop.eventually_ge_atTop 1))
  filter_upwards [h₀,eventually_ge_atTop Y,eventually_ge_atTop (Q/c),eventually_ge_atTop 1]
    with A h₁ h₂ h₃ h₄ X s o hy hX he l m hl hm hc'
  have hx := h₄.trans (hy.trans hX)
  have hx' := zero_lt_one.trans_le hx
  obtain ⟨hz,hy'⟩ := hY _ (h₂.trans hy)
  have hs := slow_split_le hy' (zero_lt_one.trans_le (h₄.trans hy))
  have hm' : Q ≤ m := Nat.cast_le.mp (((div_le_iff₀' hc).mp
    (h₃.trans (hy.trans hX))).trans hc')
  have hr : (l:ℝ)+m ≤ C/c*m := hm.trans (by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm X]
    exact mul_le_mul_of_nonneg_left hc' hC)
  have ht' : l+m ≤ T*⌊X⌋₊ := Nat.cast_le (α:=ℝ) |>.mp <| by rw [Nat.cast_add];exact hm.trans (ht X hx)
  by_contra! hg
  obtain ⟨q,hq,hq',hn⟩ := h l m hl hm' hr _ (s.testOne_bound hx' hs o)
    (fun p hp _ _ he => s.testOne_rule X o hs hp ((Nat.cast_le.mpr he).trans hz)) hg
  have hw := h₁ X s o hy hX he l m hl ht' q (mem_Ioc.mpr ⟨hq,hq'⟩)
  apply hn
  intro a b ha hb hb' t ht
  exact (hw _ _ ha hb hb' t ht).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left hc' (by positivity))

/-- Uniform in both endpoints. Only a lower bound on the length and an
upper bound on the right endpoint are needed. -/
theorem one_site (hc : 0 < c) (hC : 0 ≤ C) (d : ℕ) (K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ (X : ℝ) (s : GeneralSite), A ≤ s.cutoff → s.cutoff ≤ X →
    ∀ l m : ℕ, 0 < l → (l:ℝ)+m ≤ C*X → c*X ≤ m →
    (δ ≤ blockGowers (d+1) s.value l m → ∃ b, BoundedFit s.f s.cutoff b A) ∧
    (∀ b, BoundedFit s.f s.cutoff b K →
      blockGowers (d+1) (fun n => s.value n -
        s.approx X (slowSplit s.cutoff) b.H n) l m < δ) := by
  filter_upwards [one_site_bound hc hC d K hδ,one_site_bound hc hC d K (half_pos hδ)]
    with A h h' X s hy hX l m hl he hm
  constructor
  · intro hg
    by_contra! hn
    exact hg.not_gt (h X s none hy hX hn l m hl he hm)
  intro b hb
  have hh := h' X s (some b) hy hX hb l m hl he hm
  simp only [GeneralSite.testOne,div_eq_inv_mul] at hh
  rw [blockGowers_scale,norm_inv,Complex.norm_ofNat] at hh
  linarith

/-- Proposition 8.4. A single threshold serves all X ≥ y above it,
all multiplicative disk-valued inputs and all rough-cofactor tests. -/
theorem single_site (hc : 0 < c) (hC : c < C) (d : ℕ) (K : ℝ) (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ (X : ℝ) (s : GeneralSite), A ≤ s.cutoff → s.cutoff ≤ X →
    (δ ≤ windowGowers (d+1) s.value c C X → ∃ b, BoundedFit s.f s.cutoff b A) ∧
    (∀ b, BoundedFit s.f s.cutoff b K →
      windowGowers (d+1) (fun n => s.value n -
        s.approx X (slowSplit s.cutoff) b.H n) c C X < δ) := by
  have hp := hc.trans hC
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (window_card_bounds hc hC)
  filter_upwards [one_site (half_pos (sub_pos.mpr hC)) (by positivity : 0 ≤ c+C+1) d K hδ,
    eventually_ge_atTop Y,eventually_ge_atTop 1] with A h ha h₁ X s hy hX
  have hx := h₁.trans (hy.trans hX)
  have hx' := zero_lt_one.trans_le hx
  have he := hY X (ha.trans (hy.trans hX))
  exact h X s hy hX _ _ (Nat.ceil_pos.mpr (mul_pos hc hx'))
    (by linarith [Nat.ceil_lt_add_one (show 0 ≤ c*X by positivity),he.2.1])
    (by linarith [he.1])

end
end AffineElliott
end
