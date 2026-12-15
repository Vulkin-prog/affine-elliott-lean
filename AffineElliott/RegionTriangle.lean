module

public import AffineElliott.LatticeNorm

/-! # Triangle inequality for arbitrary finite lattice regions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory OAI.Erdos3
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {M s : ℕ} {u : ι → ℤ}
    {X : ℕ → ℝ} {w : ℕ → (ι → ZMod M) → ℂ} {x : ℝ}
open Chowla.LinearForms
variable {A B : ℕ → (ι → ℤ) → ℂ}

def vectorMap (ι : Type) (q : ℕ) : (ι → ℤ) →+ (ι → ZMod q) where
  toFun := reduce q
  map_zero' := by ext; simp [reduce]
  map_add' := reduce_add q

theorem finite_embedding (Q : Finset (ι → ℤ)) :
    ∃ q : ℕ, 0 < q ∧ ReflectsPairSums (vectorMap ι q) (Q : Set (ι → ℤ)) := by
  let N := univ.sup (fun p : (↥Q × ↥Q) × ι => (p.1.1.val p.2+p.1.2.val p.2).natAbs)
  let q := 2*N+1
  have hp : 0 < q := Nat.succ_pos _
  let _ : NeZero q := ⟨hp.ne'⟩
  have hh (a b : ι → ℤ) (ha : a ∈ Q) (hb : b ∈ Q) (j : ι) :
      Centered q (a j+b j) := by
    apply centered_of_small
    have hn : (a j+b j).natAbs ≤ N :=
      le_sup (f:=fun p : (↥Q × ↥Q) × ι => (p.1.1.val p.2+p.1.2.val p.2).natAbs)
        (mem_univ ((⟨a,ha⟩,⟨b,hb⟩),j))
    unfold q
    rw [← Int.natCast_natAbs]
    omega
  refine ⟨q,hp,?_⟩
  intro a ha b hb c hc d hd he
  funext j
  have h₁ : ((a j+b j:ℤ):ZMod q) = ((c j+d j:ℤ):ZMod q) := by
    rw [Int.cast_add,Int.cast_add]
    exact congrFun he j
  exact (hh a b ha hb j).val.symm.trans
    ((congrArg ZMod.valMinAbs h₁).trans (hh c d hc hd j).val)

theorem region_nonneg (K : Set (ι → ℝ)) (s : ℕ) (a : (ι → ℤ) → ℂ) (x : ℝ) :
    0 ≤ regionNorm K (s+1) a x := by
  obtain ⟨q,hq,he⟩ := finite_embedding (points K x)
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [regionNorm,finiteSupportGowersNorm_eq_restricted he]
  exact restrictedGowersNorm_nonneg _ _ _

theorem region_add (K : Set (ι → ℝ)) (s : ℕ) (a b : (ι → ℤ) → ℂ) (x : ℝ) :
    regionNorm K (s+1) (fun n => a n+b n) x ≤ regionNorm K (s+1) a x + regionNorm K (s+1) b x := by
  obtain ⟨q,hq,he⟩ := finite_embedding (points K x)
  let _ : NeZero q := ⟨hq.ne'⟩
  exact finiteSupportGowersNorm_add_of_embedding he s a b

def RegionSmall (K : Set (ι → ℝ)) (X : ℕ → ℝ) (s : ℕ) (A : ℕ → (ι → ℤ) → ℂ) :=
  Tendsto (fun i => regionNorm K (s+1) (A i) (X i)) atTop (𝓝 0)

theorem RegionSmall.add (h : RegionSmall K X s A) (h' : RegionSmall K X s B) :
    RegionSmall K X s (fun i p => A i p+B i p) := by
  unfold RegionSmall at *
  have ht := h.add h'
  rw [add_zero] at ht
  exact squeeze_zero (fun _ => region_nonneg _ _ _ _) (fun _ => region_add _ _ _ _ _) ht

omit [Fintype ι] in
theorem RegionSmall.congr (h : RegionSmall K X s A) (he : ∀ᶠ i in atTop, ∀ p, A i p = B i p) :
    RegionSmall K X s B := by
  unfold RegionSmall at *
  exact h.congr' (he.mono fun i hi => by rw [funext hi])

theorem RegionSmall.chain {C : ℕ → (ι → ℤ) → ℂ}
    (h : RegionSmall K X s (fun i p => A i p-B i p))
    (h' : RegionSmall K X s (fun i p => B i p-C i p)) :
    RegionSmall K X s (fun i p => A i p-C i p) := by
  simpa only [sub_add_sub_cancel] using h.add h'

omit [Fintype ι] in
theorem region_same (K : Set (ι → ℝ)) (X : ℕ → ℝ) (A : ℕ → (ι → ℤ) → ℂ) (s : ℕ) :
    RegionSmall K X s (fun i p => A i p-A i p) := by
  have he (i) : regionNorm K (s+1) (fun _ => 0) (X i) = 0 := by
    simp [regionNorm,finiteSupportGowersNorm,supportedCubeSum,mixedCubeProduct,Real.zero_rpow]
  simp only [RegionSmall,sub_self,he]
  exact tendsto_const_nhds

end Directions

end
end AffineElliott
end
