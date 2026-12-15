module

public import AffineElliott.ClassDilation
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! # Fixed arithmetic progressions by dilation and character orthogonality -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X : ℕ → ℝ} {f ω : ℕ → ℕ → ℂ} {q a : ℕ} {r : ℝ}

theorem principal_split (hq : 0 < q) (g : ℕ → ℂ) (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, g n) -
      (∑ a ∈ range q with ¬ a.Coprime q, classSum g x q a) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, g n * (1:DirichletCharacter ℂ q) n := by
  have hm : ∀ n ∈ Ioc 0 ⌊x⌋₊, n%q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt n hq)
  rw [sub_eq_iff_eq_add,← sum_fiberwise_of_maps_to hm g,
    ← sum_fiberwise_of_maps_to hm (fun n => g n * (1:DirichletCharacter ℂ q) n),
    sum_filter (s:=range q),← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hc : a.Coprime q
  · rw [ite_eq_right (not_not.mpr hc),add_zero]
    refine sum_congr rfl fun n hn => ?_
    have he : n.Coprime q := by
      simpa only [Nat.Coprime,Nat.gcd_comm n q,Nat.gcd_rec q n,(mem_filter.mp hn).2] using hc
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr he),mul_one]
  rw [ite_eq_left hc]
  have hz : ∑ n ∈ Ioc 0 ⌊x⌋₊ with n%q = a, g n * (1:DirichletCharacter ℂ q) n = 0 := by
    apply sum_eq_zero
    intro n hn
    have he : ¬ n.Coprime q := by
      simpa only [Nat.Coprime,Nat.gcd_comm n q,Nat.gcd_rec q n,(mem_filter.mp hn).2] using hc
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp he),mul_zero]
  rw [hz,zero_add]
  rfl

theorem character_filter [NeZero q] (ha : a < q) (hc : a.Coprime q) (g : ℕ → ℂ) (x : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ *
      ∑ n ∈ Ioc 0 ⌊x⌋₊, g n * χ n) = (q.totient:ℂ) * classSum g x q a := by
  simp_rw [mul_sum]
  rw [sum_comm,classSum,sum_filter,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_left_comm _ (g n),← mul_sum]
  simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime _ _).mpr hc),
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha]
  by_cases h : n%q = a
  · rw [ite_eq_left h.symm,ite_eq_left h,mul_comm]
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero,mul_zero]

/-- All nonunit classes are settled at smaller moduli. This also
supplies the principal character, by subtracting just those classes. -/
theorem class_prefixes (hX : Tendsto X atTop atTop) (hd : FixedDilations f ω)
    (hu : ∀ r : ℝ, 0 < r → negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n))
    (ht : ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ r : ℝ, 0 < r →
      negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n)) :
    ClassPrefixes X f := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq a ha r hr
    let _ : NeZero q := ⟨hq.ne'⟩
    by_cases hc : a.Coprime q
    · have hh (χ : DirichletCharacter ℂ q) :
          negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n) := by
        by_cases he : χ = 1
        · subst χ
          have hz := negligible_sum hX ((range q).filter (fun b => ¬ b.Coprime q))
            (fun b i => classSum (f i) (r*X i) q b) (fun b hb =>
              nonunit_classes hX hd hq ih (mem_range.mp (mem_filter.mp hb).1) (mem_filter.mp hb).2 hr)
          exact ((hu r hr).sub hz).congr (Eventually.of_forall fun i => principal_split hq _ _)
        exact ht q hq χ he r hr
      have hg := negligible_sum hX univ (fun (χ : DirichletCharacter ℂ q) i =>
        χ (a:ZMod q)⁻¹ * ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, f i n * χ n) (fun χ _ => (hh χ).scale _)
      apply (hg.scale (q.totient:ℂ)⁻¹).congr
      refine Eventually.of_forall fun i => ?_
      rw [character_filter ha hc,inv_mul_cancel_left₀ (by exact_mod_cast (Nat.totient_pos.mpr hq).ne')]
    exact nonunit_classes hX hd hq ih ha hc hr

end
end AffineElliott
end
