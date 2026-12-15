module

public import AffineElliott.ParallelClasses

/-! # Theorem 9.1, simultaneous inversion and the height bound in every direction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

theorem class_inverse_one (hG : Input L) (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) (j : G) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → ∀ s : SiteData L, Admissible L s x α B →
      ∀ w : (ι → ZMod M) → ℂ, (∀ r, ‖w r‖ ≤ 1) →
        δ ≤ regionNorm K (d+1) (productRow L u s w) x →
        ∃ e, SystemFit (beta (L j).a (L j).b) (s j) e x B := by
  by_contra! hn
  let R (i : ℕ) := (i:ℝ)+1
  have hr (i) : 1 ≤ R i := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose X hx S hs w hw hl he using fun i => hn (R i) (hr i)
  have hX := tendsto_atTop_mono hx hR
  have hs' : FreeSites X (fun i => S i j) α := fun r =>
    (hR.eventually_ge_atTop r).mono fun i hi => (hs i j).lower hi
  have hz : noFit (beta (L j).a (L j).b) X (fun i => S i j) := by
    intro D
    filter_upwards [hR.eventually_ge_atTop D] with i hi
    rintro ⟨e,hfit⟩
    exact he i e (hfit.enlarge (zero_le_one.trans ((hr i).trans (hx i))) hi)
  have hq := quiet_of_noFit (hG j) (L j).forms hα hu hX hs' hz
  have hh := quiet_region h.body hX hM (w:=w) (Eventually.of_forall hw) h.independent
    h.positive (rows_disk S) (j:=j) hq d
  unfold RegionSmall at hh
  obtain ⟨i,hi⟩ := (hh.eventually_lt_const hδ).exists
  exact hi.not_ge (hl i)

theorem class_inverse (hG : Input L) (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x → ∀ s : SiteData L, Admissible L s x α B →
      ∀ w : (ι → ZMod M) → ℂ, (∀ r, ‖w r‖ ≤ 1) →
        δ ≤ regionNorm K (d+1) (productRow L u s w) x →
        ∃ e : FitData L, Fitted L s e x B := by
  choose D _ hd using class_inverse_one hG h hM hα hu d hδ
  obtain ⟨B,hB,hb⟩ := dominate D
  refine ⟨B,hB,?_⟩
  intro x hx s hs w hw hl
  choose e he using fun j => hd j x ((hb j).trans hx) s (hs.lower (hb j)) w hw hl
  exact ⟨e,fun j => (he j).enlarge (zero_le_one.trans (hB.trans hx)) (hb j)⟩

end Directions

end
end AffineElliott
end
