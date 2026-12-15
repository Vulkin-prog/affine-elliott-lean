module

public import AffineElliott.TwistKernel
public import AffineElliott.Agreement
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.PSeries

/-! # Uniform prime supply in short multiplicative intervals at fixed level -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace CompactPrimes
variable {q : ℕ} [NeZero q] {d x y c K t : ℝ} {χ : DirichletCharacter ℂ q}

def lane {q : ℕ} (a : ZMod q) (x : ℝ) :=
  (Ioc 0 ⌊x⌋₊).filter fun p : ℕ => p.Prime ∧ (p:ZMod q) = a

omit [NeZero q] in
theorem lane_mem {a : ZMod q} {p : ℕ} (hx : 0 ≤ x) :
    p ∈ lane a x ↔ p.Prime ∧ (p:ZMod q) = a ∧ (p:ℝ) ≤ x := by
  rw [lane,mem_filter,mem_Ioc,Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

theorem lane_limit {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (∑ p ∈ lane a x, log p) / x) atTop
      (𝓝 (q.totient:ℝ)⁻¹) := by
  have hu : IsUnit (a.val:ZMod q) := by rwa [ZMod.natCast_zmod_val]
  have h := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ((ZMod.isUnit_iff_coprime _ _).mp hu)
  simpa only [lane,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val] using h

theorem supply (q : ℕ) [NeZero q] (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ a : ZMod q, IsUnit a →
      c*(exp d*x) ≤ ∑ p ∈ lane a (exp d*x) \ lane a x, log p := by
  have hd' := one_lt_exp_iff.mpr hd
  let H := (q.totient:ℝ)⁻¹
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  have hH : 0 < H := by unfold H;positivity
  have h : 0 < (exp d-1)*H := mul_pos (sub_pos.mpr hd') hH
  refine ⟨(exp d-1)*H/2/exp d,by positivity,eventually_all.mpr fun a => ?_⟩
  by_cases ha : IsUnit a
  · let L := fun x : ℝ => ∑ p ∈ lane a x, log p
    have h₁ : Tendsto (fun x => exp d * (L (exp d*x)/(exp d*x)) - L x/x) atTop
        (𝓝 (exp d*H-H)) :=
      (tendsto_const_nhds.mul ((lane_limit ha).comp
        (tendsto_id.const_mul_atTop (exp_pos d)))).sub (lane_limit ha)
    filter_upwards [h₁.eventually (lt_mem_nhds (show (exp d-1)*H/2 < exp d*H-H by linarith)),
      eventually_gt_atTop 0] with x hx hx' _
    have hsub : lane a x ⊆ lane a (exp d*x) := by
      intro p hp
      obtain ⟨h₁,h₂,h₃⟩ := (lane_mem hx'.le).mp hp
      exact (lane_mem (by positivity)).mpr ⟨h₁,h₂,h₃.trans (le_mul_of_one_le_left hx'.le hd'.le)⟩
    rw [sum_sdiff_eq_sub hsub]
    change _ ≤ L (exp d*x) - L x
    change _ < exp d * (L (exp d*x)/(exp d*x)) - L x/x at hx
    field_simp at hx ⊢
    linarith
  exact Eventually.of_forall (fun _ h => (ha h).elim)

theorem adverse (hχ : χ ≠ 1) (z : ℂ) : ∃ a : ZMod q, IsUnit a ∧ (χ a * z).re ≤ 0 := by
  by_contra! he
  have hh : 0 < ∑ a : ZMod q, (χ a * z).re := by
    refine sum_pos' (fun a _ => ?_) ⟨1,mem_univ _,he 1 isUnit_one⟩
    by_cases ha : IsUnit a
    · exact (he a ha).le
    simp [MulChar.map_nonunit χ ha]
  rw [← Complex.re_sum,← sum_mul,MulChar.sum_eq_zero_of_ne_one hχ,zero_mul,Complex.zero_re] at hh
  exact lt_irrefl _ hh


theorem one_lane (hχ : χ ≠ 1) (hx : 0 < x) (ht : |t| * d ≤ 1/2) :
    ∃ a : ZMod q, IsUnit a ∧ ∀ p ∈ lane a (exp d*x) \ lane a x,
      p.Prime ∧ p.Coprime q ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ exp d*x ∧ (twist χ t p).re ≤ 1/2 := by
  obtain ⟨a,ha,he⟩ := adverse hχ (powerPhase t x)
  refine ⟨a,ha,fun p hp => ?_⟩
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := (lane_mem (by positivity)).mp hb
  have hu : p.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (by rw [h₂];exact ha)
  have hh : x < (p:ℝ) := lt_of_not_ge fun e => hb' ((lane_mem hx.le).mpr ⟨h₁,h₂,e⟩)
  refine ⟨h₁,hu,hh,h₃,?_⟩
  have hl := log_le_log (hx.trans hh) h₃
  rw [log_mul (exp_pos _).ne' hx.ne',log_exp] at hl
  have h := Complex.re_le_norm (χ a * powerPhase t p - χ a * powerPhase t x)
  rw [Complex.sub_re,← mul_sub,norm_mul] at h
  have hp' := h.trans ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    ((power_difference t hx hh.le).trans ((mul_le_mul_of_nonneg_left
      (show log (p:ℝ)-log x ≤ d by linarith) (abs_nonneg _)).trans ht)))
  rw [twist,← arch_eq h₁.pos,← power_nat _ h₁.pos,h₂]
  linarith

end CompactPrimes

end
end AffineElliott
end
