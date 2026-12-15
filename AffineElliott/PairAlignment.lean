module

public import AffineElliott.PairMoments
public import AffineElliott.PairRows
public import AffineElliott.CandidateSeparation

/-! # Aligning the two copies of each fast site before projecting the moments -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

theorem Close.bar {s : GeneralSite} {t K : ℝ}
    (h : Close (s.choose true).f s.cutoff K t) : Close s.f s.cutoff K (-t) := by
  obtain ⟨q,hq,hq',χ,hχ,hd⟩ := h
  let : NeZero q := ⟨hq.ne'⟩
  refine ⟨q,hq,hq',χ⁻¹,hχ.inv,?_⟩
  have he := distance_inverse χ t s.cutoff (fun n => conj (s.f n))
  simp only [starRingEnd_self_apply] at he
  exact he.trans_le hd

theorem Close.standard {s : GeneralSite} {t K α X : ℝ} {k : ℕ}
    (h : Close s.f s.cutoff K t) (hq : K ≤ log X)
    (hd : K ≤ fitCost α/4 * log (log X)) (ht : |t| ≤ X^(k+1)) :
    ∃ c : Candidate, c.standard s k X α ∧ c.t = t := by
  obtain ⟨q,hq',hq'',χ,hχ,he⟩ := h
  exact ⟨⟨q,hq',χ,hχ,t⟩,⟨hq''.trans hq,ht,he.trans hd⟩,rfl⟩

namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X Y K ε α : ℝ} {w : ℕ → ℂ}

/-- The first Kátai step gives the fast heights and specifies a single
trial height at the distinguished site, with no restriction on its distance. -/
def Preliminary (v : Fin (k+1) → ℝ) (s : Fin k → GeneralSite) (X K : ℝ) :=
  ∃ t : Fin k → ℝ, Resonance v (fill t) X K ∧
    ∀ j, Close (s j).f (s j).cutoff K (t j)

theorem Preliminary.enlarge {v : Fin (k+1) → ℝ} {s : Fin k → GeneralSite} {C : ℝ}
    (h : Preliminary v s X K) (hx : 0 ≤ X) (he : K ≤ C) : Preliminary v s X C := by
  obtain ⟨t,ht,hc⟩ := h
  exact ⟨t,ht.enlarge hx he,fun j => (hc j).enlarge he⟩

theorem align (hGRH : DirichletLNonvanishingRightOfHalf) {v : Fin (k+1) → ℝ}
    (hk : 0 < k) (hne : p ≠ q) (hinj : Function.Injective (roots v p q))
    (hK : 1 ≤ K) (hα : 0 < α) (hu : α ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℝ in atTop, ∀ s : Fin k → GeneralSite,
      (∀ j, (s j).admissible X α) →
      Simultaneous (roots v p q) (fun j => (both s j).f) (fun j => (both s j).cutoff) X K →
      Preliminary v s X B := by
  obtain ⟨B,hB,h⟩ := recover v hk hne hK
  have h₀ := fitCost_pos hα
  have h₁ : 0 < fitCost α/4 := by positivity
  let D := ((2*k:ℕ):ℝ) + 1
  refine ⟨B,hK.trans hB,?_⟩
  filter_upwards [matches_unique hGRH hα hu (by unfold D;simp : 1 ≤ D) D,
    tendsto_log_atTop.eventually_ge_atTop K,loglog_grows.eventually_ge_atTop (K/(fitCost α/4)),
    eventually_ge_atTop 1,eventually_ge_atTop (amplification (roots v p q)*K)]
    with X hsep hl he hx hp s hs hs'
  have hd : K ≤ fitCost α/4 * log (log X) := by
    rw [mul_comm]
    exact (div_le_iff₀ h₁).mp he
  obtain ⟨T,hT,hc⟩ := hs'
  have ht (j) : |T j| ≤ X^(2*k+1) := by
    refine (height_bound hinj hx (zero_le_one.trans hK) hT j).trans ?_
    apply (mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hx) _)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx (by omega)
  let t := fun j => T ((index k).symm (false,j))
  let u := fun j => T ((index k).symm (true,j))
  have hh (e : Bool) (j : Fin k) :
      Close ((s j).choose e).f (s j).cutoff K (T ((index k).symm (e,j))) := by
    simpa only [both,Equiv.apply_symm_apply] using! hc ((index k).symm (e,j))
  have hc' (j) : Close (s j).f (s j).cutoff K (t j) := hh false j
  have hal (j) : |-t j-u j| ≤ 400 := by
    obtain ⟨c,hc₁,he₁⟩ := (hc' j).standard hl hd (ht _)
    have hq : Close (s j).f (s j).cutoff K (-u j) := Close.bar (hh true j)
    have ht' : |-u j| ≤ X^(2*k+1) := by rw [abs_neg];exact ht _
    obtain ⟨c',hc₂,he₂⟩ := hq.standard hl hd ht'
    have hh' := (hsep _ (hs j) _ _ (hc₂.matches (hK.trans hl)) (hc₁.matches (hK.trans hl))).2.2
    rw [he₁,he₂,show -u j-t j = -t j-u j by ring] at hh'
    exact hh'.le
  refine ⟨t,h X hx T hT t ?_,fun j => (hc' j).enlarge hB⟩
  intro i
  obtain ⟨⟨e,j⟩,rfl⟩ := (index k).symm.surjective i
  cases e
  · simp [reflect,t]
  simpa only [reflect,Equiv.apply_symm_apply,↓reduceIte] using hal j

end Paired

end
end AffineElliott
end
