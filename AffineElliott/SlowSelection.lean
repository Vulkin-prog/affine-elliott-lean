module

public import AffineElliott.SlowSubtraction
public import AffineElliott.MomentSlices

/-! # Uniform class estimates for a missing fit or a specified one -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- In the missing case the exclusion radius is chosen in the proof.
In the approximation case the radius of the specified fit is an input. -/
def SingleChoice (f : ℕ → ℂ) (y A K : ℝ) : Option Candidate → Prop
  | none => ∀ c, ¬ BoundedFit f y c A
  | some c => BoundedFit f y c K

def PhaseSite.testOne (s : PhaseSite) (X : ℝ) : Option Candidate → ℕ → ℂ
  | none => s.value
  | some c => s.residual X (slowSplit s.cutoff) c.H

theorem PhaseSite.testOne_bound (s : PhaseSite) (X : ℝ) (o : Option Candidate) (n : ℕ) :
    ‖s.testOne X o n‖ ≤ 1 := by
  cases o with
  | none => exact s.bound _
  | some c => exact s.residual_bound X _ c.phase _

variable {δ K r : ℝ} {s : ℕ → PhaseSite} {X A : ℕ → ℝ} {o : ℕ → Option Candidate}

theorem testOne_dilations (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (X : ℕ → ℝ) (o : ℕ → Option Candidate) :
    FixedDilations (fun i => (s i).testOne (X i) (o i)) (fun i => (s i).f) := by
  intro d hd
  filter_upwards [hy.eventually slow_range,(slowSplit_grows.comp hy).eventually_ge_atTop d]
    with i hi hz
  have hu := (hi (s i) rfl).nested
  refine ⟨(s i).phase.2 d hd,fun n hn => ?_⟩
  cases o i with
  | none => exact (s i).acts hd (hz.trans hu) hn
  | some c => exact (s i).residual_acts _ c.phase hu hd hz hn

theorem testOne_characters (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (ha : Tendsto A atTop atTop) (hX : ∀ i, (s i).cutoff ≤ X i)
    (hc : ∀ i, SingleChoice (s i).f (s i).cutoff (A i) K (o i))
    {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b) (hr : 0 < r) :
    negligible X (fun i => tested ψ 0 (r*X i) ((s i).testOne (X i) (o i))) := by
  intro δ hδ
  obtain ⟨C,_,hd⟩ := slow_detection ψ hr hδ
  filter_upwards [hy.eventually hd,ha.eventually_ge_atTop C,
    hy.eventually (slow_subtraction ψ hr K hδ)] with i hi ha' h
  have hc' := hc i
  cases he : o i with
  | none =>
    rw [he] at hc'
    by_contra! hh
    obtain ⟨c,_,hf⟩ := hi _ (hX i) (s i) rfl hh
    exact hc' c (hf.mono ha')
  | some c =>
    rw [he] at hc'
    exact h _ (hX i) (s i) c rfl hc'

theorem testOne_classes (hy : Tendsto (fun i => (s i).cutoff) atTop atTop)
    (ha : Tendsto A atTop atTop) (hX : ∀ i, (s i).cutoff ≤ X i)
    (hc : ∀ i, SingleChoice (s i).f (s i).cutoff (A i) K (o i)) :
    ClassPrefixes X (fun i => (s i).testOne (X i) (o i)) := by
  have hx := tendsto_atTop_mono hX hy
  apply class_prefixes hx (testOne_dilations hy X o)
  · intro r hr
    apply (testOne_characters hy ha hX hc (1 : DirichletCharacter ℂ 1) hr).congr
    refine Eventually.of_forall fun i => sum_congr rfl fun n hn => ?_
    simp [twist,Subsingleton.elim (n:ZMod 1) 1]
  intro q hq χ _ r hr
  let _ : NeZero q := ⟨hq.ne'⟩
  apply (testOne_characters hy ha hX hc χ hr).congr
  exact Eventually.of_forall fun i => sum_congr rfl fun n _ => by simp [twist]

theorem phase_residues (K : ℝ) {q : ℕ} (hq : 0 < q) (T : ℕ) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (X : ℝ) (s : PhaseSite) (o : Option Candidate),
      A ≤ s.cutoff → s.cutoff ≤ X → SingleChoice s.f s.cutoff A K o →
        residueBound (s.testOne X o) q (T * ⌊X⌋₊) (δ*X) := by
  by_contra! hn
  let A := fun i : ℕ => (i:ℝ)+1
  have ha : Tendsto A atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose X s o hy hX hc hh using fun i => hn (A i) (by unfold A; linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hy' := tendsto_atTop_mono hy ha
  have hg := testOne_classes hy' ha hX hc
  obtain ⟨i,hi⟩ := (residue_grid (tendsto_atTop_mono hX hy')
    (fun i => (s i).testOne_bound (X i) (o i)) (hg q hq) T hδ).exists
  exact hh i hi

end
end AffineElliott
end
