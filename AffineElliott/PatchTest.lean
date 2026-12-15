module

public import AffineElliott.PatchCells

/-! # Restriction of a lattice test to a patch and exact recombination -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι : Type} [Fintype ι] {u : ι → ℤ} {P : Patch} {x c C : ℝ} {p : ℕ}
    {X : ℕ → ℝ} {M : ℕ} {U : ℕ → (ι → ℤ) → ℂ}
    {F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ}

def project {M N : ℕ} (h : M ∣ N) (r : ι → ZMod N) : ι → ZMod M :=
  fun j => ZMod.castHom h (ZMod M) (r j)

omit [Fintype ι] in
theorem project_reduce {M N : ℕ} (h : M ∣ N) (p : ι → ℤ) :
    project h (reduce N p) = reduce M p := by ext j; simp [project,reduce]

def refineProfile {M N : ℕ} (h : M ∣ N)
    (F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ) :=
  fun i r => F i (project h r)

theorem Test.refine (h : Test X U F) {N : ℕ} (hd : M ∣ N) :
    Test X U (refineProfile hd F) := by
  obtain ⟨B,hB,hc⟩ := h.compact
  refine ⟨⟨?_,h.disk,h.real.mono fun i hi r => hi _⟩,B,hB,
    hc.mono fun i hi => ⟨hi.1,fun r => hi.2 _⟩⟩
  filter_upwards [h.tracks] with z hz k hk p hp
  simpa only [refineProfile,project_reduce] using hz k hk p hp

theorem location_avoid (hu : u ≠ 0) (hp : p.Prime) (t : ℝ) :
    ∀ᵐ z, location p u z ≠ t := by
  have hh : 0 < (3/4:ℝ)*(p:ℝ) := by have := hp.pos; positivity
  filter_upwards [form_avoid hu (t/(3/4*(p:ℝ)))] with z hz
  exact fun he => hz ((eq_div_iff hh.ne').mpr ((mul_comm _ _).trans he))

theorem cell_stable (P : Patch) (hu : u ≠ 0) :
    ∀ᵐ z : ι → ℝ, ∀ y : ℕ → ι → ℝ, Tendsto y atTop (𝓝 z) →
      ∀ᶠ i in atTop, ∀ r, P.cell u r (y i) ↔ P.cell u r z := by
  filter_upwards [location_avoid hu P.prime P.h,location_avoid hu P.prime (P.h+1)]
    with z hl hr y hy
  have hc : Continuous (location P.p u) := continuous_const.mul (form_continuous u)
  have hv := (hc.tendsto z).comp hy
  have h₁ : ∀ᶠ i in atTop, (P.h:ℝ) ≤ location P.p u (y i) ↔ P.h ≤ location P.p u z := by
    rcases hl.lt_or_gt with h|h
    · exact (hv.eventually_lt_const h).mono fun _ hi => iff_of_false hi.not_ge h.not_ge
    exact (hv.eventually (lt_mem_nhds h)).mono fun _ hi => iff_of_true hi.le h.le
  have h₂ : ∀ᶠ i in atTop, location P.p u (y i) < (P.h:ℝ)+1 ↔ location P.p u z < (P.h:ℝ)+1 := by
    rcases hr.lt_or_gt with h|h
    · exact (hv.eventually_lt_const h).mono fun _ hi => iff_of_true hi h
    exact (hv.eventually (lt_mem_nhds h)).mono fun _ hi => iff_of_false hi.not_gt h.not_gt
  filter_upwards [h₁,h₂] with i hi hi' r
  simp only [Patch.cell,Set.mem_Ico,hi,hi']

def onCell (P : Patch) (u : ι → ℤ) (x : ℝ) (n : ι → ℤ) : ℂ :=
  if P.contains u x n then 1 else 0

def realCell (P : Patch) (u : ι → ℤ) (M : ℕ)
    (r : ι → ZMod (M*P.h)) (z : ι → ℝ) : ℂ :=
  if P.cell u (project (dvd_mul_left P.h M) r) z then 1 else 0

theorem cell_test (P : Patch) (hu : u ≠ 0) (X : ℕ → ℝ) (M : ℕ) :
    Multiplier X (fun i => onCell P u (X i)) (fun _ => realCell P u M) := by
  refine ⟨?_,Eventually.of_forall fun _ n => ?_,Eventually.of_forall fun _ r => ⟨?_,fun z => ?_⟩⟩
  · filter_upwards [cell_stable P hu] with z hz k hk p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [hz _ hp] with i hi
    simp only [onCell,Patch.contains,realCell,project_reduce,hi,sub_self]
  · unfold onCell
    split <;> simp
  · apply Measurable.ite _ measurable_const measurable_const
    by_cases h : slot P.p P.h u (project (dvd_mul_left P.h M) r) = P.r
    · simp only [Patch.cell,h,and_true]
      have hc : Continuous (location P.p u) := continuous_const.mul (form_continuous u)
      exact measurableSet_Ico.preimage hc.measurable
    simp [Patch.cell,h]
  unfold realCell
  split <;> simp

def part (P : Patch) (u : ι → ℤ) (X : ℕ → ℝ) (U : ℕ → (ι → ℤ) → ℂ) :=
  fun i n => U i n * onCell P u (X i) n

def realPart (P : Patch) (u : ι → ℤ) (F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ) :=
  fun i r z => refineProfile (dvd_mul_right M P.h) F i r z * realCell P u M r z

theorem Test.part (h : Test X U F) (P : Patch) (hu : u ≠ 0) :
    Test X (Directions.part P u X U) (realPart P u F) :=
  (h.refine (dvd_mul_right M P.h)).mul (cell_test P hu X M)

theorem part_mem {i : ℕ} {n : ι → ℤ} (h : part P u X U i n ≠ 0) :
    U i n ≠ 0 ∧ P.contains u (X i) n := by
  refine ⟨left_ne_zero_of_mul h,?_⟩
  by_contra hn
  exact h (by simp [part,onCell,hn])

theorem part_on (P : Patch) (u : ι → ℤ) (U : ℕ → (ι → ℤ) → ℂ)
    (hX : Tendsto X atTop atTop) : ∀ᶠ i in atTop, OnPatch P u (X i) (part P u X U i) :=
  (hX.eventually_ge_atTop 4).mono fun _ hx _ h => Patch.contains_index hx (part_mem h).2

def InBand (X : ℕ → ℝ) (U : ℕ → (ι → ℤ) → ℂ) (u : ι → ℤ) (c C : ℝ) :=
  ∀ᶠ i in atTop, ∀ n, U i n ≠ 0 → form u (scaled (X i) n) ∈ Set.Icc c C

theorem partition_mean {Ω : Finset Patch} {i : ℕ}
    (hp : ∀ n : ι → ℤ, U i n ≠ 0 → ∃! P, P ∈ Ω ∧ P.contains u (X i) n)
    (hf : Function.HasFiniteSupport (U i)) (V : (ι → ℤ) → ℂ) :
    latticeMean (X i) (fun n => U i n * V n) =
    ∑ P ∈ Ω, latticeMean (X i) (fun n => part P u X U i n * V n) := by
  rw [← latticeMean_sum _ Ω (fun P n => part P u X U i n * V n)
    (fun P _ => (hf.mul_left _).mul_left _)]
  apply latticeMean_congr
  intro n
  by_cases he : U i n = 0
  · simp [part,he]
  obtain ⟨P,⟨hP,he'⟩,h⟩ := hp n he
  rw [sum_eq_single_of_mem P hP]
  · simp [part,onCell,he']
  intro Q hQ hne
  have h₀ : ¬Q.contains u (X i) n := fun e => hne (h Q ⟨hQ,e⟩)
  simp [part,onCell,h₀]

end Directions

end
end AffineElliott
end
