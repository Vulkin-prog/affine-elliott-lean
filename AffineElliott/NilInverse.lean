module

public import AffineElliott.NilMaximum

/-! # From the full nilsequence supremum to all positive local Gowers orders -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH Chowla
open Chowla.Direct (NativeWord NativeSource)
open Chowla.Wave (Source)
variable {j u h : ℕ} {q δ : ℝ} {X Y : ℕ → ℝ} {s : ℕ → Signal} {H : ℕ → ℕ}
open OAI.Erdos3
attribute [local instance] Direct.Geometry.lie Direct.Geometry.algebra Direct.Geometry.topology
  Direct.Geometry.topologicalAdd Direct.Geometry.continuousSMul Direct.Geometry.hausdorff

theorem native_translate {w : ℤ → ℂ} (hw : NativeWord j q w) (a : ℤ) :
    NativeWord j q (fun n => star (w (n-a))) := by
  obtain ⟨d,D,T,ht,ht',rfl⟩ := hw
  let t : D.Observable q := ⟨T.conjugate,ht,ht'⟩
  obtain ⟨g,hg⟩ := Direct.Geometry.word_affine t T.orbit (-a) 1
  have he : Direct.Geometry.word t g = fun n => star (T.eval (fun _ => n-a)) := by
    funext n
    rw [hg,Nat.cast_one,one_mul,neg_add_eq_sub]
    rfl
  rw [← he]
  exact Direct.Geometry.native_word t g

theorem nil_correlate (σ : Signal) (w : ℤ → ℂ) (u h : ℕ) :
    ‖finiteCorrelation (Ico 0 (h:ℤ)) (fun x => @Signal.value σ (u+x.toNat)) w‖ =
      nilValue σ h u (u+h) (fun n => star (w (n-u))) := by
  rw [finiteCorrelation,expect_eq_sum_div_card,nilValue,
    show (Ico 0 (h:ℤ)).card = h by simp [Int.card_Ico]]
  congr 2
  refine sum_bij' (fun x _ => u+x.toNat) (fun n _ => (n:ℤ)-u) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Ico] at hx ⊢
    omega
  · intro n hn
    rw [mem_Ico] at hn ⊢
    omega
  · intro x hx
    rw [mem_Ico] at hx
    omega
  · intro n hn
    rw [mem_Ico] at hn
    omega
  intro x hx
  simp [Int.toNat_of_nonneg (mem_Ico.mp hx).1]

def arrayNorm (σ : Signal) (j u h : ℕ) :=
  blockGowers j (@Signal.value σ) u h

def arrayAverage (σ : Signal) (j : ℕ) (y : ℝ) (h : ℕ) :=
  (∑ n ∈ Ico ⌈y⌉₊ ⌈2*y⌉₊, arrayNorm σ j n h) / y

theorem gowers_nil (hj : 1 ≤ j) (hδ : 0 < δ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ σ : Signal, ∀ u h : ℕ, 0 < h →
      arrayNorm σ (j+1) u h ≤ δ + nilMax σ j q u h / κ := by
  obtain ⟨C,hC,h⟩ := Direct.exists_native_inverse j hj
  let p := max 2 (-log δ)
  let q := (p+C)^C
  have hp : 2 ≤ p := le_max_left ..
  have he : exp (-p) ≤ δ := (exp_le_exp.mpr
    (neg_le.mp (le_max_right (2:ℝ) (-log δ)))).trans_eq (exp_log hδ)
  have hp' : 0 ≤ p := by linarith
  refine ⟨q,by unfold q; positivity,exp (-q),exp_pos _,?_⟩
  intro σ u m hm
  rcases le_or_gt (arrayNorm σ (j+1) u m) δ with h₁|h₁
  · exact h₁.trans (le_add_of_nonneg_right (div_nonneg (nil_nonneg ..) (exp_pos _).le))
  obtain ⟨w,hw,h₂⟩ := h p hp m hm (fun x => @Signal.value σ (u+x.toNat))
    (fun _ _ => @Signal.bound σ _) (he.trans_lt h₁)
  rw [nil_correlate] at h₂
  have hh := h₂.trans (nil_test (native_translate hw u) le_rfl (Nat.le_add_right ..) le_rfl σ)
  exact (blockGowers_le_one j u m (fun _ _ => @Signal.bound σ _)).trans
    ((one_le_div (exp_pos _)).mpr hh |>.trans (le_add_of_nonneg_left hδ.le))

theorem average_estimate (hj : 1 ≤ j) (hδ : 0 < δ) :
    ∃ q : ℝ, 0 ≤ q ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ σ : Signal, ∀ y : ℝ, 1 ≤ y →
      ∀ h : ℕ, 0 < h → arrayAverage σ (j+1) y h ≤ 2*δ + nilAverage σ j q y h / κ := by
  obtain ⟨q,hq,κ,hκ,h⟩ := gowers_nil hj hδ
  refine ⟨q,hq,κ,hκ,?_⟩
  intro σ y hy m hm
  have hy' := zero_lt_one.trans_le hy
  rw [arrayAverage,nilAverage,div_le_iff₀ hy']
  refine (sum_le_sum (fun n _ => h σ n m hm)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,add_mul,div_right_comm,
    div_mul_cancel₀ _ hy'.ne',mul_right_comm (2:ℝ)]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (real_starts hy) hδ.le) _

end
end AffineElliott
end
