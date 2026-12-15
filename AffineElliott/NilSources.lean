module

public import AffineElliott.NativeBlocks
public import Chowla.Waves.Plain
public import OAI.Combinatorics.Progressions.Nilpotent.NativeNilsequenceExpansion

/-! # Local decay for arbitrary bounded nilsequence complexity -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH Chowla
open Chowla.Direct (NativeWord NativeSource)
open Chowla.Wave (Source)
variable {j u h : ℕ} {q δ : ℝ} {X Y : ℕ → ℝ} {s : ℕ → Signal} {H : ℕ → ℕ}

/-- All fixed finite selections of observables work, including selections
which were not made by the inverse theorem. -/
theorem sources_decay (hGRH : DirichletLNonvanishingRightOfHalf) (hj : 1 ≤ j)
    (hq : 0 ≤ q) {A : Source} (hn : NativeSource j q A) :
    Ladder.LocalDecay A := by
  have hA := hn.bounds hj hq
  have hI : Minimax.InverseFamily NativeWord :=
    ⟨fun _ _ _ h => h.bound, Direct.exists_native_inverse⟩
  obtain ⟨_,t,ht,h⟩ := Minimax.estimates_of_native_source hj hA hn hI
    (Minimax.all_comparisons j q hq)
  have hm := Terminal.terminal_estimate hGRH j q A hj hq hn
  intro b hb
  let c := min t (1/2)
  have hc : 0 < c := lt_min ht (by norm_num)
  have hc' : c < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  exact Ladder.local_of_marked (Ladder.theta_of_grh hGRH) hA.waveNets (h c hc (min_le_left ..))
    hm hc hc' (fun _ h _ hz => A.system.rotate _ hz h) hb

attribute [local instance] Direct.Geometry.lie Direct.Geometry.algebra Direct.Geometry.topology
  Direct.Geometry.topologicalAdd Direct.Geometry.continuousSMul Direct.Geometry.hausdorff

theorem cover_native (hq : 0 ≤ q) (hδ : 0 < δ) :
    ∃ A : Source, (∃ Q : ℝ, 0 ≤ Q ∧ NativeSource j Q A) ∧
      ∀ w, NativeWord j q w → ∃ v ∈ A.tests, ∀ n, ‖conj (w n) - v n‖ ≤ δ := by
  obtain ⟨C,_,hc⟩ := Direct.exists_roster j
  obtain ⟨B,hB⟩ := hc q hq
  obtain ⟨S,hS⟩ := B.exists_frozen (lt_min hδ zero_lt_one) (min_le_right ..)
  refine ⟨B.source S,⟨_,by positivity,B,S,rfl⟩,?_⟩
  intro w hw
  have hw' : NativeWord j q (fun n => conj (w n)) := by
    obtain ⟨d,D,T,hT,hb,rfl⟩ := hw
    exact ⟨d,D,T.conjugate,hT,hb,rfl⟩
  obtain ⟨v,hv,he⟩ := hS _ (hB _ hw')
  exact ⟨v,hv,fun n => (he n).trans (min_le_left ..)⟩

def Comparable (X Y : ℕ → ℝ) := ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in atTop, X i / C ≤ Y i ∧ Y i ≤ C * X i

theorem Comparable.scale (hX : Tendsto X atTop atTop) {b : ℝ} (hb : 0 < b) :
    Comparable X (fun i => b * X i) := by
  let C := max 1 (max b b⁻¹)
  have hc : 1 ≤ C := le_max_left ..
  refine ⟨C,hc,?_⟩
  filter_upwards [hX.eventually_ge_atTop 0] with i hi
  rw [div_eq_inv_mul]
  exact ⟨mul_le_mul_of_nonneg_right
    (inv_le_of_inv_le₀ hb ((le_max_right b b⁻¹).trans (le_max_right ..))) hi,
    mul_le_mul_of_nonneg_right ((le_max_left b b⁻¹).trans (le_max_right ..)) hi⟩

theorem Comparable.large (h : Comparable X Y) (hX : Tendsto X atTop atTop) :
    Tendsto Y atTop atTop := by
  obtain ⟨C,hC,h⟩ := h
  exact tendsto_atTop_mono' _ (h.mono fun _ hi => hi.1) (hX.atTop_div_const (zero_lt_one.trans_le hC))

theorem Comparable.ceil (h : Comparable X Y) (hX : Tendsto X atTop atTop) :
    Comparable X (fun i => ⌈Y i⌉₊) := by
  have hY := h.large hX
  obtain ⟨C,hC,h⟩ := h
  have hc := zero_lt_one.trans_le hC
  refine ⟨C+1,by linarith,?_⟩
  filter_upwards [h,hX.eventually_ge_atTop 1,hY.eventually_ge_atTop 0] with i hi hx hy
  refine ⟨(div_le_div_of_nonneg_left (by linarith : 0 ≤ X i) hc (by linarith)).trans
    (hi.1.trans (Nat.le_ceil _)),?_⟩
  linarith [Nat.ceil_lt_add_one hy,hi.2]

theorem decay_peak {A : Source} (hA : Ladder.LocalDecay A) (hs : ArrayControl X s)
    (hy : Comparable X Y) (hh : Tendsto H atTop atTop) (hle : ∀ᶠ i in atTop, (H i:ℝ) ≤ Y i)
    (hδ : 0 < δ) :
    ∀ᶠ i in atTop,
      (∑ n ∈ Ico ⌈Y i⌉₊ ⌈2*Y i⌉₊, @Ladder.peak (s i) A.system n (H i)) ≤ Y i * H i * δ := by
  obtain ⟨C,hC,hc⟩ := hy.ceil hs.1
  obtain ⟨D,hD⟩ := hA _ (half_pos hδ)
  have ht := arrays_comparable (Y:=fun i => ⌈Y i⌉₊) (tendsto_arrays hs) hC hc
  filter_upwards [ht.eventually hD,hh.eventually_ge_atTop D,hh.eventually_gt_atTop 0,hle]
    with i hi hd hi' h
  have hm := hi _ _ rfl hd (Nat.cast_le.mp (h.trans (Nat.le_ceil _)))
  simpa only [Levels.Harmonic.points,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    @Wave.sum_peak_real A.system (H i) (δ/2) (Y i) (s i) h hi' (half_pos hδ).le hm

end
end AffineElliott
end
