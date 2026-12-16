module

public import AffineElliott.MaskProgression

/-! # The precise threshold for Elliott tests at a moving prime cutoff -/
open Real Finset Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott.Frequency
@[expose] public section

variable {ι : Type*} {l : Filter ι} {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
  {A X Z : ι → ℝ} {H : ∀ q : ℕ, DirichletCharacter ℂ q → Prop}

/-- The height and modulus use the parameter A. The prime cutoff Z is
independent. H specifies which characters are to be tested. -/
def Uniform (l : Filter ι) (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ)
    (H : ∀ q : ℕ, DirichletCharacter ℂ q → Prop) (X A Z : ι → ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in l,
    ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ),
      (∀ j, MultiplicativeDisk (f j)) → Weight M w →
      (∃ j, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ A i → ∀ χ : DirichletCharacter ℂ q, H q χ →
        ∀ t : ℝ, |t| ≤ A i * X i ^ (k-1) → A i ≤ distSq (f j) (twist χ t) (Z i)) →
      ‖partialSum (entry a b f w) ⌊X i⌋₊‖ ≤ η * X i

/-- Sufficiency only requires tests of primitive characters. -/
theorem uniform_of_gap (ha : Forms a b) (hi : InverseAt a b M 1)
    (hh : ∀ q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → H q χ)
    (hx : Tendsto X l atTop)
    (hg : Tendsto (fun i => A i - penalty (X i) (Z i)) l atTop) :
    Uniform l a b M H X A Z := by
  intro η hη
  obtain ⟨C,_,hc⟩ := adaptive ha hi hη
  filter_upwards [hx.eventually hc,hx.eventually (eventually_gt_atTop 1),
    hg.eventually (eventually_gt_atTop C)] with i hu hx' hA f w hf hw hj
  have hs : C + penalty (X i) (Z i) < A i := lt_sub_iff_add_lt.mp hA
  have hca : C ≤ A i := (le_add_of_nonneg_right (penalty_ge hx' _)).trans hs.le
  obtain ⟨j,hj⟩ := hj
  refine hu f w hf hw ⟨j,fun q hq hq' χ hχ t ht => ⟨Z i,hs.trans_le ?_⟩⟩
  exact hj q hq (hq'.trans hca) χ (hh q χ hχ) t
    (ht.trans (mul_le_mul_of_nonneg_right hca (pow_nonneg (zero_lt_one.trans hx').le _)))

/-- The converse needs no analytic inverse theorem, and no restrictions on
the family of tested characters. -/
theorem gap_of_uniform (ha : Forms a b) (hx : Tendsto X l atTop) (hz : Tendsto Z l atTop)
    (hu : Uniform l a b M H X A Z) :
    Tendsto (fun i => A i - penalty (X i) (Z i)) l atTop := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨η,Y,hη,h⟩ := obstruction a b ha.2.1 C
  filter_upwards [hx.eventually h,hz.eventually (eventually_ge_atTop Y),hu η hη]
    with i hi hy htest
  change C ≤ A i - penalty (X i) (Z i)
  rw [le_sub_iff_add_le]
  by_contra! hsmall
  obtain ⟨f,hf,_,_,hs,hd⟩ := hi
  refine hs.not_ge (htest (fun _ => f) (fun _ => 1) (fun _ => hf)
    ⟨fun _ => rfl,fun _ => by simp⟩ ⟨⟨0,ha.1⟩,?_⟩)
  exact fun q _ _ χ _ t _ => hsmall.le.trans (hd (Z i) hy q χ t)

/-- Necessary and sufficient for cancellation uniform in the multiplicative
functions and in the weight of fixed period. Both X and Z must tend to
infinity. No relative growth condition is imposed on them. -/
theorem criterion (ha : Forms a b) (hi : InverseAt a b M 1)
    (hh : ∀ q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → H q χ)
    (hx : Tendsto X l atTop) (hz : Tendsto Z l atTop) :
    Uniform l a b M H X A Z ↔ Tendsto (fun i => A i - penalty (X i) (Z i)) l atTop :=
  ⟨gap_of_uniform ha hx hz,uniform_of_gap ha hi hh hx⟩

end
end AffineElliott.Frequency
end
