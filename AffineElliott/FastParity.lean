module

public import AffineElliott.ParityMean
public import AffineElliott.Replacement

/-! # Centered mixed moments for every site in the main cutoff range -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {X : ℕ → ℝ} {s : ℕ → PhaseSite} {e : Bool} {α : ℝ}

def trivialFit : Candidate := ⟨1,one_pos,1,DirichletCharacter.isPrimitive_one_level_one,0⟩

theorem trivial_height : trivialFit.H = fun _ => 1 := by
  funext n
  change fullTwist (1:DirichletCharacter ℂ 1) 0 n = 1
  have he : ∀ d : ZMod 1, (1 : DirichletCharacter ℂ 1) d = 1 := fun d => by
    rw [Subsingleton.elim (d:ZMod 1) 1,map_one]
  simp [fullTwist,arch,extendedChar,fromPrimes,Finsupp.prod,he]

theorem trivial_fits {s : PhaseSite} (hf : s.f = parityPhase false)
    {x : ℝ} (hl : 1 ≤ log x) (hx : 0 < x) (α : ℝ) : trivialFit.fits s x 1 (fitCost α) := by
  rw [Candidate.fits]
  refine ⟨by simpa [trivialFit],by simpa [trivialFit] using hx.le,?_⟩
  rw [hf]
  change distSq _ (twist (1:DirichletCharacter ℂ 1) 0) _ ≤ _
  rw [level_one_distance]
  have hd : distSq (parityPhase false) (arch 0) s.cutoff = 0 := by
    simp [parityPhase,distSq,arch]
  rw [hd]
  exact mul_nonneg (sq_nonneg _) (log_nonneg hl)

theorem trivial_predict {s : PhaseSite} (hf : s.f = parityPhase false) (X z : ℝ) :
    s.approx X z trivialFit.H = s.predict false X := by
  rw [trivial_height]
  have hm : s.middle z (fun _ => 1) = observe s.cutoff s.B := by
    funext n
    simp [PhaseSite.middle,middlePart,ratio,observe,hf,parityPhase]
  funext n
  rw [PhaseSite.approx,PhaseSite.amplitude,hm]
  by_cases hn : n = 0 <;> simp [PhaseSite.model,ratio,lowPart,hf,parityPhase,
    PhaseSite.predict,PhaseSite.parityMean,positivePart,hn]

theorem fast_unsigned (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase false) :
    PrefixMoments X (fun i => (s i).noise false (X i)) := by
  have he := subtraction_control hGRH (c:=fun _ => trivialFit) hX hα hu le_rfl hs (by
    filter_upwards [hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with i hx hl
    exact trivial_fits (hf i) hl hx α)
  have ht : ArrayControl X (fun i => (s i).remainder trivialFit (X i) α) :=
    ⟨hX,⟨α/3,by positivity,he.1⟩,⟨subtractRate α,(subtraction_parameters hα hu).1,he.2⟩⟩
  have hh := ArrayLimit.prefix (s:=fun i => (s i).remainder trivialFit (X i) α) (X:=X)
    (tendsto_arrays ht) hGRH
  change PrefixMoments X (fun i => (s i).residual (X i) (splitScale (X i) α) trivialFit.H) at hh
  have he' (i : ℕ) : (s i).residual (X i) (splitScale (X i) α) trivialFit.H =
      (s i).noise false (X i) := by
    funext n
    rw [PhaseSite.residual,trivial_predict (hf i),PhaseSite.noise]
  simpa only [he'] using hh

theorem PrefixMoments.half {f : ℕ → ℕ → ℂ} (h : PrefixMoments X f) :
    PrefixMoments X (fun i n => f i n / 2) := by
  intro J hJ C P hP a ha t ht
  apply ((h J hJ C P hP a ha t ht).scale (2⁻¹ ^ J.card)).congr
  refine Eventually.of_forall fun i => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : ∀ j : ℕ, (if j ∈ C then conj (f i (n+j) / 2) else f i (n+j) / 2) =
      (2:ℂ)⁻¹ * (if j ∈ C then conj (f i (n+j)) else f i (n+j)) := by
    intro j
    split <;> simp [div_eq_inv_mul,map_ofNat]
  simp only [mixedTerm,he,prod_mul_distrib,prod_const]

theorem prefix_zero (hX : Tendsto X atTop atTop) :
    PrefixMoments X (fun _ _ => 0) := by
  intro J hJ C P hP a ha t ht
  simpa [mixedTerm,hJ.card_pos.ne'] using (negligible_zero (E:=ℂ) hX)

theorem fast_signed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase true) :
    PrefixMoments X (fun i => (s i).noise true (X i)) := by
  have hm : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i in atTop,
      ¬ HasFit (s i).f (X i) (s i).cutoff A (α/4) := by
    intro A hA
    have hA' := zero_le_one.trans hA
    filter_upwards [hs,hX.eventually (liouville_distance hGRH hA' hα (half_pos hα)),
      (tendsto_log_atTop.comp hX).eventually_gt_atTop 1,hX.eventually_gt_atTop 1] with i hi hh hl hx
    rintro ⟨q,hq,hb,χ,_,t,ht,hd⟩
    let _ : NeZero q := ⟨hq.ne'⟩
    have hb' := hb.trans (rpow_le_rpow (log_nonneg hx.le)
      ((log_le_sub_one_of_pos (zero_lt_one.trans hx)).trans (sub_le_self _ zero_le_one)) hA')
    have hu := hh _ hi.1 hi.2 q hb' χ t ht
    rw [hf] at hd
    change distSq liou (twist χ t) _ ≤ _ at hd
    linarith [mul_pos hα (log_pos (show 1 < log (X i) from hl))]
  have ha := ArrayLimit.prefix (s:=fun i => (s i).signal) (X:=X)
    (tendsto_arrays (no_fit_array hX hα (by positivity : 0 < α/4) hs hm)) hGRH
  have he (i : ℕ) : (s i).noise true (X i) = fun n => (s i).value n / 2 := by
    funext n
    simp [PhaseSite.noise,PhaseSite.predict,PhaseSite.parityMean,positivePart]
  simp_rw [he]
  exact ha.half

theorem fast_noise (hGRH : DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hα : 0 < α) (hu : α ≤ 1)
    (hs : ∀ᶠ i in atTop, (s i).admissible (X i) α)
    (hf : ∀ i, (s i).f = parityPhase e) :
    PrefixMoments X (fun i => (s i).noise e (X i)) := by
  cases e
  · exact fast_unsigned hGRH hX hα hu hs hf
  exact fast_signed hGRH hX hα hs hf

end
end AffineElliott
end
