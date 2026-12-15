module

public import AffineElliott.PartialGeneral
public import AffineElliott.GlobalGowers

/-! # Gowers replacement in the presence of several slow cutoffs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


theorem SeparatedMoments.global {X : ℕ → ℝ} {V : ℕ → ℕ → ℂ} {D : ℕ}
    (h : SeparatedMoments D X V) (hX : Tendsto X atTop atTop)
    (hb : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 2) (d : ℕ) :
    Tendsto (fun i => globalGowers (d+1) (V i) (X i)) atTop (𝓝 0) :=
  UniformSmall.global (separated_local_gowers hX (dyadSize_top.comp hX) 1 d hb h)
    hX (Eventually.of_forall fun _ => le_rfl) zero_le_one hb

open ErdosGRH
namespace PartialModel
variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ} {α D ε δ : ℝ}
    {m : Fin k → Bool}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}

theorem switch_rule (hGRH : DirichletLNonvanishingRightOfHalf)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hX : Tendsto X atTop atTop)
    (hy : GrowingSites X s)
    (hs : ∀ᶠ i in atTop, ∀ j, m j = true → (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, m j = true → (c i j).matchesSite (s i j) (X i) D ε) :
    SwitchRule X M (fun i j => (s i j).value) (fun i => general (X i) α m (s i) (c i)) := by
  intro t a b ha j e r w hw
  let z := fun i => splitScale (X i) α
  let m' := fun l => m (j l)
  let r' := fun l => if m' l then r l else true
  let U := fun i l => (s i (j l)).variant (z i) (c i (j l)) (e l) (r' l)
  let T := fun i l => (c i (j l)).choose (e l)
  let P := fun i l => (s i (j l)).prefactor (X i) (z i) (c i (j l)) (e l) (r' l)
  have hU : GrowingSites X U := by
    simpa only [GrowingSites,U,GeneralSite.variant_eq] using
      (show (∀ l, Tendsto (fun i => (s i (j l)).cutoff) atTop atTop) ∧
        ∀ᶠ i in atTop, ∀ l, (s i (j l)).cutoff ≤ X i from
        ⟨fun l => hy.1 _,hy.2.mono fun _ hh l => hh _⟩)
  have hmain := general_transfer hGRH ha hM hα hu hD he hX hU hw (m:=m') (c:=T)
    (hs.mono fun i h l hl => by
      simpa only [U,GeneralSite.admissible,GeneralSite.variant_eq] using h (j l) hl)
    (hc.mono fun i h l hl => (h (j l) hl).variant _ _ _)
  apply joint_scaled_switch ha hX hw (c:=P) (r:=r') hmain
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl l
  by_cases hm : m (j l) = true
  · have hz := GeneralSite.split_le (hi (j l) hm) hα hl
    refine ⟨GeneralSite.prefactor_bound _ _ _ hx hz,fun n hn => ?_⟩
    have h := GeneralSite.variant_scale (c i (j l)) (e l) (r' l) (X i) hz hn
    refine ⟨?_,?_,?_⟩
    · simpa only [switched,general,ite_apply,r',m',hm,↓reduceIte,modelSite,z,U,P] using h.1
    · rw [chosen,conjChoice_norm]
      exact general_disk hx hl hα hi _ _ _
    simpa only [chosen,general,r',m',hm,↓reduceIte,modelSite,z,T,U,P] using h.2
  simp only [P,r',m',hm,Bool.false_eq_true,↓reduceIte,GeneralSite.prefactor,norm_one,le_refl,true_and]
  intro n _
  simp only [switched,chosen,general,U,r',m',hm,Bool.false_eq_true,↓reduceIte,GeneralSite.variant,
    GeneralSite.choose_value,ite_apply,ite_self,one_mul,conjChoice_norm]
  exact ⟨trivial,(s i (j l)).bound n,trivial⟩

/-- First replacement in Theorem 8.1, allowing any number of untouched
sites at cutoffs tending to infinity independently. -/
theorem global (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hD : 1 ≤ D)
    (he : 2*ε < fitCost α) (hX : Tendsto X atTop atTop)
    (hy : GrowingSites X s)
    (hs : ∀ᶠ i in atTop, ∀ j, m j = true → (s i j).admissible (X i) α)
    (hc : ∀ᶠ i in atTop, ∀ j, m j = true → (c i j).matchesSite (s i j) (X i) D ε)
    (hw : ∀ i, Weight M (w i)) (d : ℕ) :
    Tendsto (fun i => globalGowers (d+1) (fun n => markedRow a b (s i) (w i) n -
      siteRow a b (general (X i) α m (s i) (c i)) (w i) n) (X i)) atTop (𝓝 0) := by
  have hv := (switch_rule hGRH hM hα hu hD he hX hy hs hc).separated
    ha (formGap_spec a b) hX hw
  refine hv.global hX ?_ d
  filter_upwards [hs,hX.eventually_gt_atTop 0,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
    with i hi hx hl n
  exact (norm_sub_le _ _).trans ((add_le_add (markedRow_bound (hw i) a b n)
    (siteRow_bound a b (general_disk hx hl hα hi _) (hw i) n)).trans_eq (by norm_num))

end PartialModel

end
end AffineElliott
end
