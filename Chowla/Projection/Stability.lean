module

public import Chowla.Ladder.Array
public import Chowla.PrimeTwist.Fejer

/-! # Conjugation and changes by bounded factors in the array filter -/
@[expose] public noncomputable section
open Filter Finset Real
open scoped ComplexConjugate
namespace Chowla

@[instance_reducible] def mirror (s : Signal) : Signal where
  value n := conj (@Signal.value s n)
  phase p := conj (@rot s p)
  bound n := by rw [Complex.norm_conj]; exact @Signal.bound s n
  unit p := by rw [Complex.norm_conj]; exact @norm_rot s p

lemma mirror_at (s : Signal) (n : ℕ) :
    @signalAt (mirror s) n = conj (@signalAt s n) := by
  change (if n = 0 then 0 else conj (@Signal.value s n)) = _
  by_cases hn : n = 0 <;> simp [signalAt,hn]

namespace Ladder
open PrimeTwist.Spectrum

lemma mirror_tests {s : Signal} {A : ℕ} {x : ℝ} (h : @TestsAt s A x) :
    @TestsAt (mirror s) A x := by
  refine @TestsAt.mk (mirror s) A x ?_ ?_
  · intro p hp hlog n
    rw [mirror_at,mirror_at,h.acts p hp hlog n,map_mul]
    rfl
  intro k hk q hq hl χ t ht y hy hxy
  have hh := h.twist k hk q hl (χ.ringHomComp (starRingEnd ℂ)) (-t) (by simpa using ht)
    y hy hxy
  convert hh using 2
  rw [← Complex.norm_conj (∑ n ∈ Ioc 0 ⌊y⌋₊, @signalAt s n *
    χ.ringHomComp (starRingEnd ℂ) n * (n:ℂ)^(((↑(-t):ℂ))*Complex.I)),map_sum]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have h₀ : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
  rw [mirror_at,← osc_log_nat t h₀,← osc_log_nat (-t) h₀,map_mul,map_mul,
    MulChar.ringHomComp_apply,starRingEnd_self_apply]
  simp only [osc,← Complex.exp_conj, map_mul,map_neg, Complex.conj_I,Complex.conj_ofReal,
    mul_neg,Complex.ofReal_neg,neg_mul,neg_neg]

theorem mirror_tendsto {X : ℕ → ℝ} {s : ℕ → Signal}
    (h : Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays) :
    Tendsto (fun i => (⟨mirror (s i),X i⟩ : Spot)) atTop arrays := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  obtain ⟨A,hA⟩ := arrays_iff.mp (show ∀ᶠ d in arrays, d ∈ S from hS)
  have he : ∀ᶠ d in arrays, Budget A d := arrays_iff.mpr ⟨A,fun _ hh => hh⟩
  filter_upwards [h.eventually he] with i hi
  exact hA _ ⟨hi.1,fun a ha x hx hr hl => mirror_tests (hi.2 a ha x hx hr hl)⟩

theorem comparable {p : Spot → Prop} (hp : ∀ᶠ d in arrays, p d)
    {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) :
    ∀ᶠ d in arrays, ∀ x : ℝ, a*d.x ≤ x → x ≤ b*d.x → p ⟨d.sig,x⟩ := by
  let C := max 1 (max a⁻¹ b)
  have hC : 1 ≤ C := le_max_left ..
  have hc := zero_lt_one.trans_le hC
  have he := shift_arrays_range hp 1 hc
  filter_upwards [he,base_large.eventually_gt_atTop C,
    (R_tendsto.comp base_large).eventually_ge_atTop (log C),
    (R_tendsto.comp base_large).eventually_ge_atTop (log 2)] with d hd hx hr hs x hl hu
  have hx' : C < d.x := hx
  have h₀ := hc.trans hx'
  have h₁ : d.x/C ≤ x := by
    apply le_trans _ hl
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_comm₀ hc ha).mpr ((le_max_left ..).trans (le_max_right ..))) h₀.le
  have h₂ := hu.trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..) : b ≤ C) h₀.le)
  have ht := ((one_lt_div hc).mpr hx').trans_le h₁
  have h₃ := log_le_log (div_pos h₀ hc) h₁
  have h₄ := log_le_log (zero_lt_one.trans ht) h₂
  rw [log_div h₀.ne' hc.ne'] at h₃
  rw [log_mul hc.ne' h₀.ne'] at h₄
  change log C ≤ R d.x at hr
  change log 2 ≤ R d.x at hs
  apply hd _ h₁
  · have h₅ : log x ≤ 2*log d.x := by linarith [log_le_log hc hx'.le]
    have h₆ := log_le_log (log_pos ht) h₅
    rw [log_mul (by norm_num) (log_pos (hC.trans_lt hx')).ne'] at h₆
    unfold R at *
    linarith
  · rw [abs_le]; constructor <;> linarith

end Ladder
end Chowla
