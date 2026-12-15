module

public import AffineElliott.Waves
public import AffineElliott.QuietSum

/-! # Exact class factorization on positive projections -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {u : ι → ℤ}
    {R : Parallel} {α x B : ℝ} {X : ℕ → ℝ} {s : ℕ → Fin (R.k+1) → GeneralSite}
    {e : ℕ → Fin (R.k+1) → Candidate}

theorem Positive.large (hu : Positive K u) (hK : Body K) (hX : Tendsto X atTop atTop) (N : ℕ) :
    ∀ᶠ i in atTop, ∀ n : ι → ℤ, scaled (X i) n ∈ K → N ≤ (u ⬝ᵥ n).toNat := by
  obtain ⟨c,_,hc,h⟩ := hu.band hK
  filter_upwards [(hX.atTop_mul_const hc).eventually_ge_atTop (N:ℝ),
    hX.eventually_gt_atTop 0] with i hi hx n hn
  have hh := (h _ hn).1
  rw [form_scaled,le_div_iff₀ hx,mul_comm] at hh
  have he : (N:ℤ) ≤ u ⬝ᵥ n := by exact_mod_cast (hi.trans hh)
  omega

namespace Parallel

def scalar (R : Parallel) (x α : ℝ) (s : Fin (R.k+1) → GeneralSite) (e : Fin (R.k+1) → Candidate) :=
  ∏ r, (s r).amplitude x (freeCut s x α r) (e r).H

def rotor (R : Parallel) (u : ι → ℤ) (x : ℝ) (e : Fin (R.k+1) → Candidate) :=
  directional u R.a R.b (fun j => (e j).t) x

def envelope (R : Parallel) (u : ι → ℤ) (x α : ℝ) (s : Fin (R.k+1) → GeneralSite)
    (e : Fin (R.k+1) → Candidate) (z : ι → ℝ) :=
  R.scalar x α s e * R.rotor u x e z

omit [Fintype ι] in
theorem scalar_disk (R : Parallel) (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    {s : ℕ → Fin (R.k+1) → GeneralSite} (hs : FreeSites X s α)
    (e : ℕ → Fin (R.k+1) → Candidate) :
    ∀ᶠ i in atTop, ‖R.scalar (X i) α (s i) (e i)‖ ≤ 1 := by
  filter_upwards [hs 1,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1,
    hX.eventually_ge_atTop 1] with i hi hl hx
  obtain ⟨hz,hy⟩ := hi.common hu le_rfl hl
  refine prod_unit_bound fun r _ => ?_
  rw [← GeneralSite.rebase_amplitude (s i r) (e i r) hx (hz r) hy]
  exact GeneralSite.amplitude_bound _ (zero_lt_one.trans_le hx) hy (e i r).phase

theorem rotor_waves (hK : Body K) (hp : Positive K u) (hB : 0 ≤ B)
    (hX : Tendsto X atTop atTop)
    (he : ∀ᶠ i in atTop, SystemFit (beta R.a R.b) (s i) (e i) (X i) B) :
    Waves K (fun i => R.rotor u (X i) (e i)) :=
  direction_waves hK hp R.forms hB hX (he.mono fun _ hi => hi.1)

theorem envelope_waves (hK : Body K) (hp : Positive K u) (hB : 0 ≤ B) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) (hs : FreeSites X s α)
    (he : ∀ᶠ i in atTop, SystemFit (beta R.a R.b) (s i) (e i) (X i) B) :
    Waves K (fun i => R.envelope u (X i) α (s i) (e i)) :=
  (Waves.constants (R.scalar_disk hu hX hs e)).mul (rotor_waves hK hp hB hX he)

theorem factor (R : Parallel) (hK : Body K) (hp : Positive K u) (hu : α ≤ 1)
    (hX : Tendsto X atTop atTop) {s : ℕ → Fin (R.k+1) → GeneralSite} (hs : FreeSites X s α)
    (e : ℕ → Fin (R.k+1) → Candidate) :
    ∀ᶠ i in atTop, ∀ n : ι → ℤ, scaled (X i) n ∈ K →
      model R.a R.b (X i) α (s i) (e i) (u ⬝ᵥ n).toNat =
        R.envelope u (X i) α (s i) (e i) (scaled (X i) n) *
        finiteRow R.a R.b (splitScale (X i) 1)
          (commonSites (X i) α (s i) (e i)) (e i) (u ⬝ᵥ n).toNat := by
  have hlarge := eventually_all.mpr fun j => lin_large (R.forms.2.1 j) (R.b j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlarge
  filter_upwards [hs 1,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1,
    hX.eventually_gt_atTop 0,hp.large hK hX N] with i hi hl hx hh n hn
  have hpos := hN _ (hh n hn)
  have hz := (hi.common hu le_rfl hl).1
  have he : X i * form u (scaled (X i) n) = ((u ⬝ᵥ n).toNat:ℝ) := by
    rw [form_scaled,mul_div_cancel₀ _ hx.ne',← Int.cast_natCast,
      Int.toNat_of_nonneg (dot_pos hp hx hn).le]
  simp only [model,freeModel,siteRow,envelope,scalar,rotor,directional,he,
    finiteRow,arithmeticRow,commonSites,fun j => GeneralSite.rebase_part (s i j) (e i j) (X i)
      (hz j),logWave_integer _ hpos,GeneralSite.approx,positivePart,fun j => (hpos j).ne',
    ite_false,GeneralSite.assemble,prod_mul_distrib]
  ring

end Parallel

end Directions

end
end AffineElliott
end
