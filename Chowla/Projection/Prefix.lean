module

public import Chowla.Projection.Cut
public import Chowla.Projection.Residue
public import Chowla.Waves.Scalar
public import Mathlib.Topology.Algebra.Order.Floor

/-! # Real prefix moments at arbitrary outer scales and residues -/
@[expose] public noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Projection
open Levels Ladder Wave Law

def moment (y : ℕ → ℝ) (s : Finset ℕ) (g : ℕ → ℝ) (N : ℕ) :=
  (∑ x ∈ Ioc 0 N, g x * ∏ j ∈ s, y (x+j)) / (N : ℝ)

variable {g : ℕ → ℝ} {P : ℕ} {s : Finset ℕ} {y : Obs} {X : ℕ → ℝ}

theorem integer_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hy : UnitBound y) (hd : Dilates y)
    (hc : ∀ A : Source, LocalDecay A →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, Across fun n x =>
        @Ladder.mean (realSignal (y n) (hy n)) A.system ⌈x⌉₊ h ≤ ε)
    (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun N => moment (y N) s g N) atTop (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u : Cut := ⟨U,hU,y,hy,hd⟩
  have ht : Transfer u := hc
  have h₁ := periodic_moment (g := fun _ n => g n) u (scalar hGRH u ht) s hs
    (fun _ => hg) hp (fun _ => hper)
  have h₂ := tendsto_I u 1 ((show Bdd (fun _ n => g n) from ⟨1,fun _ => hg⟩).mul
    (u.unit_y.prod_shifts s).bdd)
  rw [h₁] at h₂
  refine h₂.congr (fun N => ?_)
  rw [raw,one_mul,moment]
  congr 1
  refine sum_bij (fun n _ => n+1) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_range] at hn
    exact mem_Ioc.mpr (by omega)
  · intro i _ j _ he
    omega
  · intro n hn
    rw [mem_Ioc] at hn
    exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
  · intro n _
    rfl

theorem real_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hX : Tendsto X atTop atTop) (hy : UnitBound y) (hd : Dilates y)
    (hc : ∀ A : Source, LocalDecay A →
      UniformLocal X (fun i => realSignal (y i) (hy i)) A.system)
    {t : ℝ} (ht : 0 < t) (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun i => moment (y i) s g ⌊t * X i⌋₊) atTop (𝓝 0) := by
  let N := fun i => ⌊t * X i⌋₊
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (hX.const_mul_atTop ht)
  apply tendsto_fibres hN
  intro k
  let v := chooseRow N k y
  refine ⟨fun n => moment (v n) s g n, integer_moment hGRH (choose_bound hy N k)
    (choose_dilates hd N k) (fun A he => choose_local hX ht k hy (hc A he))
    hs hg hp hper,?_⟩
  intro n hn
  have hv : v n = y (k n) := ite_eq_left hn
  change moment (v n) s g n = moment (y (k n)) s g (N (k n))
  rw [hv,hn]

/-- For the projections the local estimates follow from the two complex
rows, with no twisted-sum estimates imposed on the real array itself. -/
theorem projected_moment (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    {f : ℕ → Signal} {z : ℕ → ℕ → ℂ}
    (hf : Tendsto (fun i => (⟨f i,X i⟩ : Spot)) atTop arrays)
    (hz : ∀ i n, ‖z i n‖ = 1) (hsl : Tuning.Slow X z)
    (hd : Dilates (fun i => read (f i) (z i)))
    {t : ℝ} (ht : 0 < t) (hs : s.Nonempty) (hg : ∀ n, |g n| ≤ 1)
    (hp : 0 < P) (hper : ∀ n i, g (n+i*P) = g n) :
    Tendsto (fun i => moment (read (f i) (z i)) s g ⌊t * X i⌋₊) atTop (𝓝 0) :=
  real_moment hGRH (base_large.comp hf) (fun i => read_unit _ (hz i)) hd
    (fun _ he => projected_local hf hz hsl he) ht hs hg hp hper

end Chowla.Projection
