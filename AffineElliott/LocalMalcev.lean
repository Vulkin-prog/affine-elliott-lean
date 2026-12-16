module

public import AffineElliott.MalcevWords
public import AffineElliott.LocalArray

/-! # The average of the full Mal'cev supremum -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH Chowla
open Chowla.Direct (NativeWord)
variable {X Y : ℕ → ℝ} {s : ℕ → Signal} {H : ℕ → ℕ} {T : ℝ}

def malcevValues (σ : Signal) (k m : ℕ) (T : ℝ) (u h : ℕ) :=
  insert (0:ℝ) {v | ∃ l r : ℕ, u ≤ l ∧ l ≤ r ∧ r ≤ u+h ∧
    ∃ w : ℤ → ℂ, Malcev.Word k m T w ∧ nilValue σ h l r w = v}

def malcevAverage (σ : Signal) (k m : ℕ) (T y : ℝ) (h : ℕ) :=
  (∑ u ∈ Ico ⌈y⌉₊ ⌈2*y⌉₊, sSup (malcevValues σ k m T u h)) / y

theorem malcev_compare {k m j : ℕ} {q : ℝ}
    (hw : ∀ w : ℤ → ℂ, Malcev.Word k m T w → NativeWord j q w)
    (σ : Signal) {y : ℝ} (hy : 0 ≤ y) (h : ℕ) :
    0 ≤ malcevAverage σ k m T y h ∧ malcevAverage σ k m T y h ≤ nilAverage σ j q y h := by
  have sub (u : ℕ) : malcevValues σ k m T u h ⊆ nilValues σ j q u h := by
    rintro _ (rfl|⟨l,r,hl,hlr,hr,w,h',rfl⟩)
    · exact Set.mem_insert ..
    exact Or.inr ⟨l,r,hl,hlr,hr,w,hw w h',rfl⟩
  have hb (u : ℕ) : BddAbove (nilValues σ j q u h) := ⟨1,nil_bound σ j q u h⟩
  exact ⟨div_nonneg (sum_nonneg fun u _ =>
    le_csSup ((hb u).mono (sub u)) (Set.mem_insert ..)) hy,
    div_le_div_of_nonneg_right (sum_le_sum fun u _ =>
      csSup_le_csSup (hb u) ⟨_,Set.mem_insert ..⟩ (sub u)) hy⟩

/-- The simultaneous maximum in Theorem 10.1 in the coordinates of Lemma 10.2.
The degree bound is on each polynomial in the logarithm. The test, lattice
and subinterval may all depend on the starting point. -/
theorem local_malcev (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) (hy : Comparable X Y)
    (hh : Tendsto H atTop atTop) (hle : ∀ᶠ i in atTop, (H i:ℝ) ≤ Y i)
    (k m : ℕ) (ht : exp 1 ≤ T) :
    Tendsto (fun i => malcevAverage (s i) k m T (Y i) (H i)) atTop (𝓝 0) := by
  obtain ⟨j,hj,q,hq,hw⟩ := Malcev.uniform_word k m ht
  have hon : ∀ᶠ i in atTop,
      0 ≤ malcevAverage (s i) k m T (Y i) (H i) ∧
        malcevAverage (s i) k m T (Y i) (H i) ≤ nilAverage (s i) j q (Y i) (H i) := by
    filter_upwards [(hy.large hs.1).eventually_ge_atTop 0] with i hi
    exact malcev_compare hw (s i) hi (H i)
  exact squeeze_zero' (hon.mono fun _ h => h.1) (hon.mono fun _ h => h.2)
    ((local_array hGRH hs hy hh hle).1 j hj q hq)

end
end AffineElliott
end
