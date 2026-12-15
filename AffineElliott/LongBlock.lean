module

public import AffineElliott.PairWindow
public import AffineElliott.GlobalGowers

/-! # Local inverse estimates on arbitrary subintervals of positive relative length -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3 ErdosGRH
variable {u r H d : ℕ} {Y ε δ : ℝ} {F G : ℕ → ℂ}

theorem blockGowers_congr (h : ∀ n ∈ Ico u (u+r), F n = G n) :
    blockGowers d F u r = blockGowers d G u r := by
  apply finiteSupportGowersNorm_congr_on
  intro z hz
  rw [mem_Ico] at hz
  exact h _ (mem_Ico.mpr (by omega))

/-- Every point of the block can use that block in its local supremum. -/
theorem block_total (hf : ∀ n, ‖F n‖ ≤ 2) (hr : 0 < r) (hH : H ≤ r)
    (hi : Ico u (u+r) ⊆ closedDyad Y) (d : ℕ) :
    r * blockGowers (d+1) F u r ≤ maxTotal Y H 0 (blockGowers (d+1) F) := by
  have hb := fun a m (_ : 0 < m) => blockGowers_le_two d a m fun n _ => hf n
  have hsum : (r:ℝ) * blockGowers (d+1) F u r =
      ∑ _x ∈ Ico u (u+r), blockGowers (d+1) F u r := by simp
  rw [hsum]
  refine le_trans (b := ∑ x ∈ Ico u (u+r),
    localSup (closedDyad Y) H 0 (blockGowers (d+1) F) x) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg hi ?_)
  · intro n hn
    exact localSup_ge (by norm_num : (0:ℝ) ≤ 2) (fun a m h => hb a m h.1)
      ⟨hr,hH,hi,n,hn,by simp⟩
  intro n _ _
  exact localSup_nonneg (by norm_num : (0:ℝ) ≤ 2) (fun a m h => hb a m h.1)

theorem separated_blocks {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ} {D : ℕ}
    (hX : Tendsto X atTop atTop) (hb : ∀ᶠ i in atTop, ∀ x, ‖V i x‖ ≤ 2)
    (hv : SeparatedMoments D X V) (d : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ u r : ℕ, ε * X i ≤ r → Ico u (u+r) ⊆ closedDyad (X i) →
      blockGowers (d+1) (V i) u r < δ := by
  have hs := separated_local_gowers hX (tendsto_nat_floor_atTop.comp (hX.const_mul_atTop hε))
    0 d hb hv
  filter_upwards [hb,hs (ε*δ/2) (by positivity),hX.eventually_gt_atTop 0]
    with i h h₁ hx u r hr hi
  have hp := Nat.cast_pos.mp ((mul_pos hε hx).trans_le hr)
  have hh := block_total h hp (Nat.floor_le_of_le hr) hi d
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  refine lt_of_le_of_lt (hh.trans ((le_abs_self _).trans h₁)) ?_
  nlinarith [mul_pos (mul_pos hε hδ) hx]

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α : ℝ}

theorem block_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ∀ s : Fin k → GeneralSite,
      (∀ j, (s j).admissible Y α) → ∀ w : ℕ → ℂ, Weight M w →
        ∀ u r : ℕ, ε * Y ≤ r → Ico u (u+r) ⊆ closedDyad Y →
        δ ≤ blockGowers (d+1) (markedRow a b s w) u r →
        Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y K := by
  obtain ⟨K,hK,h⟩ := local_inverse hGRH ha hM hα hu 0 d (mul_pos hε hδ)
  have hk := zero_le_one.trans hK
  let L := max K (K*(1/ε)^(d+1))
  have hl : K ≤ L := le_max_left _ _
  refine ⟨L,hK.trans hl,?_⟩
  filter_upwards [eventually_ge_atTop K,(tendsto_id.const_mul_atTop hε).eventually_ge_atTop K]
    with Y hy hy' s hs w hw u r hr hi hlarge
  have hb (n) : ‖markedRow a b s w n‖ ≤ 2 := (markedRow_bound hw a b n).trans (by norm_num)
  have ht := (show K ≤ ε*Y from hy').trans hr
  have hp : (0:ℝ) < r := by linarith
  have ht' : r ≤ #(closedDyad Y) := by simpa using card_le_card hi
  have hpos : 0 < Y := by linarith
  have h₁ : ε*δ*Y ≤ _ := calc
    _ = ε*Y*δ := by ring
    _ ≤ r * blockGowers (d+1) (markedRow a b s w) u r := mul_le_mul hr hlarge hδ.le hp.le
  obtain ⟨c,hc,htc,_⟩ := h Y r hy ht ht' s hs w hw
    (h₁.trans (block_total hb (Nat.cast_pos.mp hp) le_rfl hi d))
  have hh : Y/(r:ℝ) ≤ 1/ε := by rw [div_le_div_iff₀ hp hε];linarith
  refine ⟨fun j => (c j).t,htc.enlarge hpos.le ?_,fun j =>
    ⟨(c j).q,(c j).pos,(hc j).1.trans hl,(c j).χ,(c j).primitive,(hc j).2.trans hl⟩⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg hpos.le hp.le) hh _) hk).trans (le_max_right _ _)

end
end AffineElliott
end
