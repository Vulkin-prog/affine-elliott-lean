module

public import AffineElliott.Progression

/-! # Clearing all slopes and bounding the image of a dyadic interval -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s D a₀ m₀ : ℕ} {a m : Fin s → ℕ} {b₀ B : ℤ} {b h : Fin s → ℤ}

/-- Clearing the slopes uses only fixed positive integer dilations. -/
theorem common_slopes (h₀ : 0 < a₀) (ha : ∀ j, 0 < a j) :
    ∃ (D m₀ : ℕ) (m : Fin s → ℕ),
      0 < D ∧ 0 < m₀ ∧ (∀ j, 0 < m j) ∧ m₀ * a₀ = D ∧ ∀ j, m j * a j = D := by
  let P := ∏ j, a j
  have hp : 0 < P := prod_pos fun j _ => ha j
  have hd : 0 < P*a₀ := Nat.mul_pos hp h₀
  have hv (j) : a j ∣ P*a₀ :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem a (mem_univ j)) _
  exact ⟨P*a₀,P,fun j => P*a₀ / a j,hd,hp,
    fun j => Nat.div_pos (Nat.le_of_dvd hd (hv j)) (ha j),rfl,
    fun j => Nat.div_mul_cancel (hv j)⟩

/-- Only collisions with the distinguished root are excluded. -/
theorem cleared_nonzero (hD : 0 < D) (h₀ : m₀ * a₀ = D) (ha : ∀ j, m j * a j = D)
    (hsep : ∀ j, (a₀:ℤ) * b j ≠ a j * b₀) (j : Fin s) :
    (m j:ℤ) * b j - m₀ * b₀ ≠ 0 := by
  intro he
  have hu : (m₀:ℤ)*a₀ = D := by exact_mod_cast h₀
  have hv : (m j:ℤ)*a j = D := by exact_mod_cast ha j
  apply hsep j
  apply mul_left_cancel₀ (by omega : (D:ℤ) ≠ 0)
  calc
    _ = a₀ * (a j:ℤ) * (m j * b j) := by rw [← hv]; ring
    _ = _ := by rw [sub_eq_zero.mp he,← hu]; ring

theorem lin_clear {a m n : ℕ} {b : ℤ} (h : m*a = D) (hp : 0 < lin a b n) :
    lin D ((m:ℤ)*b) n = m * lin a b n := by
  unfold lin
  rw [← h,Nat.cast_mul,mul_assoc,← mul_add]
  have hc : 0 ≤ (a:ℤ)*n+b := by unfold lin at hp; omega
  rw [Int.toNat_mul (by omega) hc,Int.toNat_natCast]

theorem translate_clear {a m n : ℕ} {b : ℤ} (h : m*a = D) (hp : 0 < lin a b n)
    (h₀ : 0 < lin D B n) :
    translateN ((m:ℤ)*b-B) (lin D B n) = m * lin a b n := by
  rw [translateN,lin_pos_eq h₀,show (D:ℤ)*n+B+(m*b-B) = (D:ℤ)*n+m*b by ring]
  exact lin_clear h hp

theorem scale_nat {X : ℝ} {I : Finset ℕ} (hX : 2 ≤ X) (hI : InScale X I)
    {n : ℕ} (hn : n ∈ I) : ⌊X⌋₊ ≤ n ∧ n ≤ 3 * ⌊X⌋₊ := by
  obtain ⟨hl,hr⟩ := hI.2 n hn
  have hf := Nat.lt_floor_add_one X
  have h₁ : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have h₂ : (2:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h₁
  constructor
  · exact (Nat.floor_mono hl).trans_eq (Nat.floor_natCast _)
  · exact_mod_cast (show (n:ℝ) ≤ 3 * ⌊X⌋₊ by linarith)

theorem scale_positive {X : ℕ → ℝ} {I : ℕ → Finset ℕ}
    (hX : Tendsto X atTop atTop) (hI : ∀ k, InScale (X k) (I k))
    (hD : 0 < D) (B : ℤ) :
    ∀ᶠ k in atTop, ∀ n ∈ I k, 0 < lin D B n := by
  filter_upwards [(tendsto_nat_floor_atTop.comp hX).eventually_gt_atTop B.natAbs,
    hX.eventually_ge_atTop 2] with k hk hx
  intro n hn
  change B.natAbs < ⌊X k⌋₊ at hk
  have hl := (scale_nat hx (hI k) hn).1
  have he := Nat.le_mul_of_pos_left n hD
  unfold lin
  rw [← Nat.cast_mul]
  omega

/-- A single fixed envelope works for all intermediate integers of the
image span, whether or not they lie on the original progression. -/
theorem grid_range {X : ℕ → ℝ} {I : ℕ → Finset ℕ}
    (hX : Tendsto X atTop atTop) (hI : ∀ k, InScale (X k) (I k))
    (hD : 0 < D) (B : ℤ) (h : Fin s → ℤ) :
    ∃ C : ℕ, (∀ j, (h j).natAbs ≤ C) ∧
      ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (leftCut D B (I k)) (rightCut D B (I k)) := by
  let K := univ.sup (fun j => (h j).natAbs)
  have hk (j) : (h j).natAbs ≤ K := le_sup (f:=fun j => (h j).natAbs) (mem_univ j)
  refine ⟨3*D+(B.natAbs+K),fun j => by have := hk j; omega,?_⟩
  filter_upwards [(tendsto_nat_floor_atTop.comp hX).eventually_gt_atTop (B.natAbs+K),
    hX.eventually_ge_atTop 2] with k hl hx
  change B.natAbs+K < ⌊X k⌋₊ at hl
  intro x hy
  obtain ⟨u,hu,v,hv,hu',hv'⟩ := span_ends (D:=D) (B:=B) (I:=I k) hy
  have hu₁ := (scale_nat hx (hI k) hu).1
  have hv₂ := (scale_nat hx (hI k) hv).2
  have h₁ := Nat.le_mul_of_pos_left u hD
  have h₂ : D*v ≤ 3*D*⌊X k⌋₊ :=
    (Nat.mul_le_mul_left _ hv₂).trans_eq (by ring)
  have h₃ := Nat.le_mul_of_pos_right (B.natAbs+K) (show 0 < ⌊X k⌋₊ by omega)
  unfold lin at hu' hv'
  rw [← Nat.cast_mul] at hu' hv'
  rw [add_mul]
  refine ⟨by omega,fun j => ?_⟩
  have := hk j
  unfold translateN
  omega

end
end AffineElliott
end
