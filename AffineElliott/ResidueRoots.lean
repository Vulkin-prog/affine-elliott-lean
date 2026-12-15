module

public import AffineElliott.FirstDigit

/-! # The first-digit average at a prime with distinct roots -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M p : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}

def SimpleRoots (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) :=
  ∃ r : Fin k → ZMod p, Function.Injective r ∧
    ∀ i n, p ∣ residueArg p (a i) (b i) n ↔ r i = (n:ZMod p)

theorem roots_of_cross (hp : p.Prime) (hs : ∀ j, ¬p ∣ a j)
    (hc : ∀ i j, i ≠ j → ¬(p:ℤ) ∣ (a i:ℤ)*b j - (a j:ℤ)*b i) :
    SimpleRoots a b p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h₀ (i) : (a i : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hs i)
  refine ⟨fun i => -(b i:ZMod p)/(a i:ZMod p),?_,?_⟩
  · intro i j h
    by_contra e
    have h' := (div_eq_div_iff (h₀ i) (h₀ j)).mp h
    apply hc i j e
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination h'
  · intro i n
    rw [← ZMod.natCast_eq_zero_iff,residue_cast hp.pos,div_eq_iff (h₀ i),mul_comm (n:ZMod p),
      neg_eq_iff_add_eq_zero,add_comm]

theorem roots_eventually (ha : Forms a b) :
    ∀ᶠ p : ℕ in atTop, p.Prime → SimpleRoots a b p := by
  have hl : ∀ᶠ p : ℕ in atTop, ∀ j, a j < p :=
    eventually_all.mpr fun j => eventually_gt_atTop _
  have hc : ∀ᶠ p : ℕ in atTop, ∀ i j, ((a i:ℤ)*b j - (a j:ℤ)*b i).natAbs < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [hl,hc] with p he hk hp
  refine roots_of_cross hp (fun j => Nat.not_dvd_of_pos_of_lt (ha.2.1 j) (he j)) ?_
  intro i j h hd
  have e : p ∣ ((a i:ℤ)*b j-(a j:ℤ)*b i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (sub_ne_zero.mpr (ha.cross h))) (hk i j) e

theorem roots_outside (ha : Forms a b) (hM : 0 < M) :
    ∃ B : ℕ, 0 < B ∧ M ∣ B ∧ ∀ p : ℕ, p.Prime → ¬p ∣ B → SimpleRoots a b p := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (roots_eventually ha)
  refine ⟨M*L.factorial,Nat.mul_pos hM (Nat.factorial_pos _),dvd_mul_right _ _,?_⟩
  intro p hp h
  exact hL p (le_of_not_gt fun e => h (dvd_mul_of_dvd_right (hp.dvd_factorial.mpr e.le) _)) hp

theorem root_product {ι : Type*} [DecidableEq ι] {r : Fin k → ι}
    (hr : Function.Injective r) (v : Fin k → ℂ) (n : ι) :
    (∏ i, if r i = n then v i else 1) = 1 + ∑ i, if r i = n then v i - 1 else 0 := by
  by_cases h : ∃ i, r i = n
  · obtain ⟨j,rfl⟩ := h
    rw [prod_eq_single_of_mem j (mem_univ _) (fun i _ hi =>
      ite_eq_right (hr.ne hi)),sum_eq_single_of_mem j (mem_univ _) (fun i _ hi =>
        ite_eq_right (hr.ne hi))]
    simp
  push Not at h
  simp [h]

theorem digit_formula (hp : p.Prime) (hr : SimpleRoots a b p) (Z : Fin k → ℕ → ℂ) :
    digitMean a b p Z = 1 + (∑ j, (Z j p - 1)) / p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr,he⟩ := hr
  have h (n : ℕ) : periodicProduct p a b (fun _ => 1) (fun j => digit p (Z j p)) n =
      1 + ∑ j, if r j = (n:ZMod p) then Z j p - 1 else 0 := by
    simp only [periodicProduct,one_mul,onForm,digit,he]
    exact root_product hr (fun j => Z j p) (n:ZMod p)
  rw [digitMean,cycle,← sum_zmod]
  simp only [h,ZMod.natCast_zmod_val,sum_add_distrib,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one]
  rw [sum_comm]
  simp [add_div,hp.ne_zero]

end
end AffineElliott
end
