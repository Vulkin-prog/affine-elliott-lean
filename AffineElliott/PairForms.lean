module

public import AffineElliott.LongBlock

/-! # Two dilations of the remaining affine forms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X Y K ε α : ℝ} {w : ℕ → ℂ}

def index (k : ℕ) : Fin (2*k) ≃ Bool × Fin k :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def side (p q : ℕ) (e : Bool) := if e then q else p

def slope (a : Fin (k+1) → ℕ) (p q : ℕ) (j : Fin (2*k)) :=
  a (index k j).2.succ * side p q (index k j).1

def shift (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (p q : ℕ) (j : Fin (2*k)) :=
  (a (index k j).2.succ : ℤ) * primeOffset (a 0) (b 0) (side p q (index k j).1) +
    b (index k j).2.succ

def center (v : Fin (k+1) → ℝ) (j : Fin k) := v j.succ - v 0

def roots (v : Fin (k+1) → ℝ) (p q : ℕ) (j : Fin (2*k)) :=
  v 0 + center v (index k j).2 / side p q (index k j).1

theorem side_cases {P : ℕ → Prop} (hp : P p) (hq : P q) (e : Bool) :
    P (side p q e) := by cases e <;> assumption

theorem beta_eq (ha : Forms a b) (hp : 0 < p) (hq : 0 < q)
    (hep : (p : ZMod (a 0)) = 1) (heq : (q : ZMod (a 0)) = 1) :
    beta (slope a p q) (shift a b p q) = roots (beta a b) p q := by
  funext j
  let i := (index k j).2.succ
  let r := side p q (index k j).1
  have hr : 0 < r := side_cases (P:=fun r => 0 < r) hp hq _
  have he : (r : ZMod (a 0)) = 1 := side_cases (P:=fun r => (r:ZMod (a 0)) = 1) hep heq _
  have he' : (a 0:ℝ)*primeOffset (a 0) (b 0) r + (b 0:ℝ) = (r:ℝ)*b 0 := by
    exact_mod_cast (show (a 0:ℤ)*primeOffset (a 0) (b 0) r + b 0 = (r:ℤ)*b 0 by
      simpa using Katai.arg_eq (b:=b 0) hr he 0)
  have hi := ha.2.1 i
  have h₀ := ha.2.1 0
  change ((((a i:ℤ)*primeOffset (a 0) (b 0) r + b i):ℤ):ℝ)/((a i*r:ℕ):ℝ) =
    (b 0:ℝ)/a 0 + ((b i:ℝ)/a i-(b 0:ℝ)/a 0)/r
  push_cast
  field_simp
  linear_combination (a i:ℝ)*he'

/-- For fixed offsets, a collision determines the ordered pair of
distinct primes uniquely, since the ratio is already in lowest terms. -/
theorem avoid_ratio (x y : ℝ) (hy : y ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, p.Prime → q.Prime → p ≠ q → x / p ≠ y / q := by
  by_cases h : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≠ v ∧ x / u = y / v
  · obtain ⟨u,v,hu,hv,_,he⟩ := h
    filter_upwards [eventually_gt_atTop u] with p hp q hp' hq hne he'
    have h₁ := (div_eq_div_iff (by exact_mod_cast hu.ne_zero : (u:ℝ) ≠ 0)
      (by exact_mod_cast hv.ne_zero : (v:ℝ) ≠ 0)).mp he
    have h₂ := (div_eq_div_iff (by exact_mod_cast hp'.ne_zero : (p:ℝ) ≠ 0)
      (by exact_mod_cast hq.ne_zero : (q:ℝ) ≠ 0)).mp he'
    have he'' : u*q = p*v := by
      apply Nat.cast_injective (R:=ℝ)
      push_cast
      apply mul_left_cancel₀ hy
      linear_combination (v:ℝ)*h₂ - (q:ℝ)*h₁
    have hd : p ∣ u*q := he''.symm ▸ dvd_mul_right p v
    rcases hp'.dvd_mul.mp hd with h|h
    · exact (not_le.mpr hp) (Nat.le_of_dvd hu.pos h)
    exact hne ((Nat.dvd_prime hq).mp h |>.resolve_left hp'.ne_one)
  exact Eventually.of_forall fun p q hp hq hne he => h ⟨p,q,hp,hq,hne,he⟩

theorem forms (ha : Forms a b) (hk : 0 < k) :
    ∃ M : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → M < p →
      (p:ZMod (a 0)) = 1 → (q:ZMod (a 0)) = 1 →
      Forms (slope a p q) (shift a b p q) := by
  let v := beta a b
  have h : ∀ᶠ p : ℕ in atTop, ∀ i j : Fin k, ∀ q : ℕ, p.Prime → q.Prime →
      p ≠ q → center v i / p ≠ center v j / q := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => avoid_ratio _ _ ?_
    exact sub_ne_zero.mpr (ha.2.2.ne (Fin.succ_ne_zero j))
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  refine ⟨B,fun p q hp hq hn hbp hep heq =>
    ⟨by omega,fun j => Nat.mul_pos (ha.2.1 _) (side_cases (P:=fun r => 0 < r) hp.pos hq.pos _),?_⟩⟩
  rw [beta_eq ha hp.pos hq.pos hep heq]
  intro i j hij
  unfold roots at hij
  have he := add_left_cancel hij
  have hf : (index k i).1 = (index k j).1 := by
    cases hi : (index k i).1 <;> cases hj : (index k j).1 <;> try rfl
    · rw [hi,hj] at he
      exact (hB p hbp.le _ _ q hp hq hn he).elim
    rw [hi,hj] at he
    exact (hB p hbp.le _ _ q hp hq hn he.symm).elim
  rw [hf] at he
  have ht : 0 < side p q (index k j).1 := side_cases (P:=fun r => 0 < r) hp.pos hq.pos _
  have he' := (div_left_inj₀ (by positivity : (side p q (index k j).1:ℝ) ≠ 0)).mp he
  exact (index k).injective (Prod.ext hf (Fin.succ_injective _ (ha.2.2 (sub_left_inj.mp he'))))

end Paired

end
end AffineElliott
end
