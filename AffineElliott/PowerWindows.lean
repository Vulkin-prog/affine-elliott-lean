module

public import AffineElliott.PowerRanges

/-! # Packing the starts of a real dyad by residues -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Mellin Chowla.Ladder Chowla.Terminal
open Chowla.MarkedArithmetic Chowla.PrimeTwist Chowla.LogWeight
open ErdosGRH
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {c α E : ℝ}
variable {D : Scene} {a b B C G K β : ℝ} {j : ℕ}
variable {u v h r : ℕ} {x : ℝ} {A : Finset ℕ}

def starts (x : ℝ) := Ico ⌈x⌉₊ ⌈2*x⌉₊

theorem mem_starts : u ∈ starts x ↔ x ≤ u ∧ (u:ℝ) < 2*x := by
  rw [starts,mem_Ico,Nat.ceil_le,Nat.lt_ceil]

def full (h u : ℕ) := Ico u (u+h)

theorem apart (he : u % h = v % h) (h' : u < v) : u + h ≤ v := by
  have hu := Nat.mod_add_div u h
  have hv := Nat.mod_add_div v h
  have hl : u/h < v/h := by
    by_contra! hl
    have := Nat.mul_le_mul_left h hl
    omega
  have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hl)
  rw [Nat.mul_succ] at this
  omega

theorem no_overlap (he : u % h = v % h) (hne : u ≠ v) :
    Disjoint (full h u) (full h v) := by
  refine disjoint_left.mpr ?_
  intro n hn hn'
  have := mem_Ico.mp hn
  have := mem_Ico.mp hn'
  rcases lt_or_gt_of_ne hne with h'|h'
  · have := apart he h'
    omega
  · have := apart he.symm h'
    omega

structure Packing (A : Finset ℕ) (x : ℝ) (h : ℕ) : Prop where
  base : 1 < x
  short : (h:ℝ) ≤ x
  location : A ⊆ starts x
  disjoint : Set.PairwiseDisjoint (↑A) (full h)

theorem Packing.bounds (p : Packing A x h) (hu : u ∈ A) {n : ℕ} (hn : n ∈ full h u) :
    x ≤ n ∧ (n:ℝ) < 3*x := by
  have h₁ := mem_starts.mp (p.location hu)
  have h₂ := mem_Ico.mp hn
  have h₃ : (n:ℝ) < u + (h:ℝ) := by exact_mod_cast h₂.2
  exact ⟨h₁.1.trans (by exact_mod_cast h₂.1), by linarith [p.short]⟩

theorem Packing.volume (p : Packing A x h) : (A.card:ℝ)*h ≤ 3*x := by
  have hu : A.biUnion (full h) ⊆ Ico ⌈x⌉₊ ⌈3*x⌉₊ := by
    intro n hn
    obtain ⟨i,hi,hni⟩ := mem_biUnion.mp hn
    rw [mem_Ico,Nat.ceil_le,Nat.lt_ceil]
    exact p.bounds hi hni
  have hcard := card_le_card hu
  rw [card_biUnion p.disjoint] at hcard
  have hv : A.card*h ≤ ⌈3*x⌉₊ - ⌈x⌉₊ := by simpa [full,Nat.card_Ico] using hcard
  have hx := p.base
  have hb : ⌈x⌉₊ ≤ ⌈3*x⌉₊ := Nat.ceil_mono (by linarith)
  have hw : (A.card:ℝ)*h + ⌈x⌉₊ ≤ (⌈3*x⌉₊ : ℝ) := by
    exact_mod_cast (show A.card*h + ⌈x⌉₊ ≤ ⌈3*x⌉₊ by omega)
  linarith [Nat.le_ceil x,Nat.ceil_lt_add_one (by linarith : 0 ≤ 3*x)]

theorem Packing.windows (p : Packing A x h) {l r : ℕ → ℕ}
    (hr : ∀ u ∈ A, u ≤ l u ∧ r u ≤ u+h) :
    Windows A (fun i => Ico (l i) (r i)) x := by
  constructor
  · intro i hi j hj hij
    exact Disjoint.mono (Ico_subset_Ico (hr i hi).1 (hr i hi).2)
      (Ico_subset_Ico (hr j hj).1 (hr j hj).2) (p.disjoint hi hj hij)
  · intro i _
    simpa only [coe_Ico] using (Set.ordConnected_Ico (a := l i) (b := r i))
  · intro i hi n hn
    obtain ⟨hl,hu⟩ := p.bounds hi (Ico_subset_Ico (hr i hi).1 (hr i hi).2 hn)
    exact ⟨hl,hu.le⟩

theorem pack_all (hx : 1 < x) (hh : 0 < h) (hs : (h:ℝ) ≤ x)
    {f : ℕ → ℝ} {M : ℝ} (hp : ∀ A, Packing A x h → ∑ u ∈ A, f u ≤ M) :
    ∑ u ∈ starts x, f u ≤ h*M := by
  have hm : ∀ u ∈ starts x, u % h ∈ range h := fun _ _ => mem_range.mpr (Nat.mod_lt _ hh)
  rw [← sum_fiberwise_of_maps_to hm]
  have hb (r : ℕ) : ∑ u ∈ starts x with u % h = r, f u ≤ M := by
    refine hp _ ⟨hx,hs,filter_subset _ _,?_⟩
    intro u hu v hv hne
    exact no_overlap ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) hne
  simpa [nsmul_eq_mul] using sum_le_card_nsmul (range h)
    (fun r => ∑ u ∈ starts x with u % h = r, f u) M (fun r _ => hb r)

end LastBlock

end
end AffineElliott
end
