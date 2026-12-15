module

public import AffineElliott.MixedArrays
public import AffineElliott.ArrayScales

/-! # Proposition 2.1 on any fixed compact interval and residue class -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
variable {ι : Type*} [DecidableEq ι] {J : Finset ι} {b : ι → ℤ} {X : ℕ → ℝ} {s : ℕ → Signal}
    {M : ℕ} {u v : ℝ}

/-- Selecting the conjugate row preserves every finite collection of tests. -/
@[instance_reducible] def selectedRow (s : ℕ → Signal) (C : Finset ι) (j : ι) (i : ℕ) : Signal :=
  if j ∈ C then Chowla.mirror (s i) else s i

theorem selected_limit (hs : ArrayLimit X s) (C : Finset ι) (j : ι) :
    ArrayLimit X (selectedRow s C j) := by
  unfold selectedRow
  by_cases hj : j ∈ C
  · simpa only [ite_eq_left hj] using hs.mirror
  simpa only [ite_eq_right hj] using hs

theorem selected_value (s : ℕ → Signal) (C : Finset ι) (j : ι) (i n : ℕ) :
    (selectedRow s C j i).value n =
      if j ∈ C then conj ((s i).value n) else (s i).value n := by
  by_cases hj : j ∈ C <;> unfold selectedRow
  · rw [ite_eq_left hj,ite_eq_left hj]
    rfl
  · rw [ite_eq_right hj,ite_eq_right hj]

theorem residue_weight (M a : ℕ) :
    Weight M (fun n => if n % M = a then 1 else 0) := by
  constructor
  · intro n
    simp [Nat.add_mod_right]
  intro n
  dsimp only
  split <;> simp

/-- The finite-set version also allows a moving lower endpoint. -/
theorem ArrayLimit.mixed (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (C : Finset ι)
    (hM : 0 < M) (a : ℕ) (L : ℕ → ℕ) (hv : 0 < v) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) ⌊v*X i⌋₊ with n % M = a,
      ∏ j ∈ J, if j ∈ C then conj ((s i).value (translateN (b j) n))
        else (s i).value (translateN (b j) n)) := by
  have hm := mixed_arrays (f := selectedRow s C) hGRH hJ hb (fun j _ => selected_limit hs C j)
    hM (fun _ => residue_weight M a) L hv (R := fun i => ⌊v*X i⌋₊) (fun _ => le_rfl)
  intro ε he
  filter_upwards [hm ε he] with i hi
  rw [sum_filter]
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_))) hi
  intro n _
  simp only [selected_value]
  split <;> simp

/-- Proposition 2.1. For a nonempty list of pairwise distinct integral
shifts, with an independent choice of conjugation at each site, the
correlation on each residue class in the interval (uX,vX] is o(X).
Values at nonpositive arguments are sent to the value at zero. Only
boundedly many summands can be affected by this convention. -/
theorem one_array (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X s) {m : ℕ} (hm : 0 < m) {h : Fin m → ℤ}
    (hh : Function.Injective h) (C : Finset (Fin m))
    (hM : 0 < M) (a : ℕ) (hu : 0 ≤ u) (hv : u < v) :
    Tendsto (fun i => (∑ n ∈ Ioc ⌊u*X i⌋₊ ⌊v*X i⌋₊ with n % M = a,
      ∏ j : Fin m, if j ∈ C then conj ((s i).value (translateN (h j) n))
        else (s i).value (translateN (h j) n)) / (X i:ℂ)) atTop (𝓝 0) := by
  have ht : ArrayLimit X s := tendsto_arrays hs
  exact negligible_limit ht.large (ht.mixed (ι := Fin m) (J := univ) (b := h) hGRH ⟨⟨0,hm⟩,mem_univ _⟩ hh.injOn
    C hM a (fun i => ⌊u*X i⌋₊) (hu.trans_lt hv))

/-- Precisely the input of Proposition 2.2, with every possible conjugation. -/
theorem ArrayLimit.prefix (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf) :
    PrefixMoments X (fun i => (s i).value) := by
  intro J hJ C P hp a _ t ht
  have hm := hs.mixed (ι := ℕ) (J := J) hGRH hJ (b := fun j => (j:ℤ))
    (by intro x _ y _ he; exact Int.ofNat_inj.mp he) C hp a (fun _ => 0) ht
  simpa only [translateN,← Int.natCast_add,Int.toNat_natCast,mixedTerm] using hm

end
end AffineElliott
end
