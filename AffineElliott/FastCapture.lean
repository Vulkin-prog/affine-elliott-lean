module

public import AffineElliott.PairCapture
public import AffineElliott.OneChoice

/-! # Uniform recovery of the fast heights and the trial modulation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X Y K ε α : ℝ} {w : ℕ → ℂ}

theorem uniform_pairs {A : Finset ℕ} {P : ℕ → ℕ → ℝ → ℝ → Prop}
    (h : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ᶠ B in atTop, ∀ᶠ X in atTop, P p q B X) :
    ∀ᶠ B in atTop, ∀ᶠ X in atTop, ∀ p ∈ A, ∀ q ∈ A, p ≠ q → P p q B X := by
  simp only [eventually_all_finset]
  intro p hp q hq
  by_cases he : p = q
  · simp [he]
  exact (h p hp q hq he).mono fun _ hb => hb.mono fun _ hx _ => hx

end Paired

/-- The first passage in Theorem 8.1. One threshold can be as small
as the common constant. The other sites determine a trial modulation
with all moment bounds, before analyzing the distinguished function. -/
theorem fast_capture (hGRH : DirichletLNonvanishingRightOfHalf)
    {k M : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ} {α δ : ℝ}
    (ha : Forms a b) (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1)
    (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℝ in atTop, ∀ s : Fin (k+1) → GeneralSite,
      B ≤ (s 0).cutoff → (∀ j : Fin k, (s j.succ).admissible X α) →
      ∀ w : ℕ → ℂ, Weight M w → δ ≤ globalGowers (d+1) (markedRow a b s w) X →
        Paired.Preliminary (beta a b) (fun j : Fin k => s j.succ) X B := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1,le_rfl,Eventually.of_forall fun X s _ _ _ _ _ =>
      ⟨fun _ => 0,fun l => ?_,fun j => Fin.elim0 j⟩⟩
    have he : l = 0 := by omega
    simp [moment,he,Paired.fill]
  have hk' := Nat.pos_of_ne_zero hk
  obtain ⟨N,hN⟩ := Paired.forms ha hk'
  obtain ⟨A,ε,hε,hA,h⟩ := Katai.block_pairs (ha.2.1 0) (b 0) N d hδ
  have he : ∀ᶠ B : ℝ in atTop, ∀ᶠ X : ℝ in atTop, ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      Paired.Captured a b p q M d α ε X B := by
    apply Paired.uniform_pairs
    intro p hp q hq hn
    obtain ⟨hp₁,hp₂,hp₃⟩ := hA p hp
    obtain ⟨hq₁,hq₂,_⟩ := hA q hq
    exact Paired.capture hGRH ha hk' hM hα hu d hε hp₁.pos hq₁.pos hn hp₂ hq₂
      (hN _ _ hp₁ hq₁ hn hp₃ hp₂ hq₂)
  obtain ⟨B,hB,hB',hB''⟩ := (he.and ((eventually_ge_atTop 1).and
    (eventually_all_finset A |>.mpr fun p _ => eventually_ge_atTop (p:ℝ)))).exists
  refine ⟨B,hB',?_⟩
  filter_upwards [h,hB,eventually_ge_atTop (4:ℝ)] with X hi h' hx s h₀ hs w hw hlarge
  let G := Paired.tailRow a b (fun j => (s j.succ).value) w
  have hr (p) (hp : p ∈ A) : PrimeRule (s 0).value p := by
    have hp' := (hA p hp).1
    exact ⟨(s 0).f p,(s 0).mult.2.1 _ hp'.pos,fun n hn hn' =>
      (s 0).value_coprime hp'.pos hn ((hB'' p hp).trans h₀) (hp'.coprime_iff_not_dvd.mpr hn')⟩
  have hg : ∀ n, ‖G n‖ ≤ 1 := siteRow_bound _ _ (fun j => (s j.succ).bound) hw
  have hm := Paired.mask_bounds hg X
  have hu' : δ ≤ globalGowers (d+1) (Katai.row (a 0) (b 0) (s 0).value (Paired.mask X G)) X := by
    rw [Paired.mask_global _ _ hx,show Katai.row (a 0) (b 0) (s 0).value G =
      markedRow a b s w from (funext (Paired.split a b (fun j => (s j).value) w)).symm]
    exact hlarge
  obtain ⟨p,hp,q,hq,hpq,hg'⟩ := hi _ _ (fun n _ => (s 0).bound n) hr hm.1 hm.2 hu'
  exact h' p hp q hq hpq _ hs w hw hg'

end
end AffineElliott
end
