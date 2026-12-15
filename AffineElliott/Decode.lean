module

public import AffineElliott.QueryList

/-! # Exact decoding by fixed dilations, with no rounding error -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s C Q M l r x i d : ℕ} {U V : ℝ} {A : Finset ℕ} {h : Fin s → ℤ}
    {w f : ℕ → ℂ} {F : Fin s → ℕ → ℂ}

/-- The shift correlation summand with the distinguished coordinate first. -/
def shiftEntry (h : Fin s → ℤ) (f : ℕ → ℂ) (F : Fin s → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) := w n * f n * ∏ j, F j (translateN (h j) n)

theorem shift_bound (h : Fin s → ℤ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hF : ∀ j n, ‖F j n‖ ≤ 1) (hw : Weight M w) (n : ℕ) :
    ‖shiftEntry h f F w n‖ ≤ 1 := by
  rw [shiftEntry,norm_mul,norm_mul,norm_prod]
  have he := (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans (hf n)
  exact (mul_le_of_le_one_left (by positivity) he).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hF j _))

/-- The only letter held at position (j,e) is a function of x+e.
It is shared by all queries through that position. -/
def letters (A : Finset ℕ) (U V : ℝ) (F : Fin s → ℕ → ℂ)
    (x : ℕ) (p : Letter s C Q) : ℂ :=
  let n := translateN p.2.val x
  if 0 < n ∧ admissibleCount A U V n then F p.1 n else 0

theorem letters_bound (A : Finset ℕ) (U V : ℝ) (hF : ∀ j n, ‖F j n‖ ≤ 1)
    (x : ℕ) (p : Letter s C Q) : ‖letters A U V F x p‖ ≤ 1 := by
  unfold letters
  dsimp only
  split
  · exact hF _ _
  · simp

/-- The phase correction at one query. -/
def coefficient (w φ : ℕ → ℂ) (x i d : ℕ) := w ((x+i)/d) * conj (φ d)

theorem coefficient_free (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    {y : ℕ} (hp : sameSlice (queryPeriod Q M) (queryCuts A Q l r) x y)
    (hw : Weight M w) (φ : ℕ → ℂ) (hi : i ∈ range Q) :
    queries A U V l r x i = queries A U V l r y i ∧
    ∀ d ∈ queries A U V l r x i, coefficient w φ x i d = coefficient w φ y i d := by
  obtain ⟨he,hd⟩ := query_slice (U:=U) (V:=V) hQ hA hp hi
  refine ⟨he,fun d h => ?_⟩
  have hmod : (x+i)/d % M = (y+i)/d % M := hd d h
  unfold coefficient
  rw [← hw.1.map_mod_nat ((x+i)/d),hmod,hw.1.map_mod_nat]

theorem coefficient_bound (hw : Weight M w) {φ : ℕ → ℂ} (hφ : ‖φ d‖ = 1)
    (x i : ℕ) : ‖coefficient w φ x i d‖ ≤ 1 := by
  rw [coefficient,norm_mul,RCLike.norm_conj,hφ,mul_one]
  exact hw.2 _

/-- Whether this term is retained at every site. -/
def fullCount (h : Fin s → ℤ) (A : Finset ℕ) (U V : ℝ) (d n : ℕ) :=
  admissibleCount A U V (d*n) ∧
    ∀ j, admissibleCount A U V (d * translateN (h j) n)

/-- Product of all the fixed dilation phases. -/
def jointPhase (ω : ℕ → ℂ) (ψ : Fin s → ℕ → ℂ) (d : ℕ) :=
  ω d * ∏ j, ψ j d

theorem jointPhase_norm {ω : ℕ → ℂ} {ψ : Fin s → ℕ → ℂ}
    (hω : ‖ω d‖ = 1) (hψ : ∀ j, ‖ψ j d‖ = 1) : ‖jointPhase ω ψ d‖ = 1 := by
  simp [jointPhase,norm_prod,hω,hψ]

theorem letters_read {n : ℕ} (hh : ∀ j, (h j).natAbs ≤ C)
    (hi : i < Q) (hd : d < 2*Q) (hd' : 0 < d) (he : x+i = d*n)
    (hn : ∀ j, 0 < translateN (h j) n) (F : Fin s → ℕ → ℂ) (A : Finset ℕ)
    (U V : ℝ) (j : Fin s) :
    letters (C:=C) (Q:=Q) A U V F x (site h C Q i d j) =
      if admissibleCount A U V (d * translateN (h j) n)
      then F j (d * translateN (h j) n) else 0 := by
  have he' : translateN (site h C Q i d j).2.val x = d * translateN (h j) n := by
    rw [translateN,site_offset hh hi hd,← add_assoc,← Nat.cast_add,he,
      translated_identity (hn j),Int.toNat_natCast]
  simp only [letters,he',Nat.mul_pos hd' (hn j),true_and]
  rfl

theorem decode {n : ℕ} {ω : ℕ → ℂ} {ψ : Fin s → ℕ → ℂ}
    (hh : ∀ j, (h j).natAbs ≤ C) (hi : i < Q) (hd : d < 2*Q) (hd' : 0 < d)
    (he : x+i = d*n) (hn : ∀ j, 0 < translateN (h j) n)
    (hc : admissibleCount A U V (d*n))
    (hω : ‖ω d‖ = 1) (hψ : ∀ j, ‖ψ j d‖ = 1) (hf : f (d*n) = ω d * f n)
    (hF : ∀ j, F j (d * translateN (h j) n) = ψ j d * F j (translateN (h j) n))
    (w : ℕ → ℂ) :
    f (x+i) * (coefficient w (jointPhase ω ψ) x i d *
      ∏ p ∈ sites h C Q i d, letters A U V F x p) =
      if fullCount h A U V d n then shiftEntry h f F w n else 0 := by
  rw [sites,prod_image (site_inj _ _ _ _ _).injOn]
  simp_rw [letters_read hh hi hd hd' he hn,coefficient,he,Nat.mul_div_cancel_left n hd',hf]
  unfold fullCount
  by_cases hg : ∀ j, admissibleCount A U V (d * translateN (h j) n)
  · rw [ite_eq_left (And.intro hc hg)]
    simp only [hg,ite_true,hF,prod_mul_distrib,shiftEntry]
    have hφ : jointPhase ω ψ d * conj (jointPhase ω ψ d) = 1 := by
      rw [Complex.mul_conj',jointPhase_norm hω hψ]; simp
    conv_rhs => rw [← one_mul (w n * f n * _),← hφ]
    unfold jointPhase
    ring
  · have heq : (∏ j, if admissibleCount A U V (d * translateN (h j) n)
        then F j (d * translateN (h j) n) else 0) = 0 := by
      obtain ⟨j,hj⟩ := not_forall.mp hg
      exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
    rw [heq,mul_zero,mul_zero,ite_eq_right (fun e => hg e.2)]

end
end AffineElliott
end
