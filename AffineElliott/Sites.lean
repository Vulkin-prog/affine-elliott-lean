module

public import AffineElliott.Prediction
public import AffineElliott.DivisorBudget

/-! # Geometry of the sampling positions for nonzero integral shifts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Translation of a positive integer by a possibly negative shift. -/
def translateN (h : ℤ) (n : ℕ) := ((n:ℤ)+h).toNat

/-- Half-width of the list of possible offsets. -/
def radius (C Q : ℕ) := (2*C+1)*Q

/-- A position includes the side index. Two equal shifts at different
side indices still give separate letters. -/
abbrev Letter (s C Q : ℕ) :=
  Fin s × ↥(Icc (-(radius C Q:ℤ)) (radius C Q:ℤ))

variable {s C Q i d e : ℕ} {h : Fin s → ℤ}

theorem letter_count (s C : ℕ) (hQ : 0 < Q) :
    Fintype.card (Letter s C Q) ≤ s * (4*C+3) * Q := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Int.card_Icc,mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have he : (4*C+3)*Q = 2*radius C Q + Q := by unfold radius; ring
  omega

/-- The same letter is used each time a position recurs. Outside the
encountered range the offset defaults to zero. -/
def site (h : Fin s → ℤ) (C Q i d : ℕ) (j : Fin s) : Letter s C Q :=
  let e : ℤ := i + h j * d
  (j, if he : e ∈ Icc (-(radius C Q:ℤ)) (radius C Q:ℤ) then ⟨e,he⟩
      else ⟨0,mem_Icc.mpr (by omega)⟩)

theorem site_inj (h : Fin s → ℤ) (C Q i d : ℕ) : Function.Injective (site h C Q i d) :=
  fun _ _ he => congrArg Prod.fst he

theorem site_offset (hh : ∀ j, (h j).natAbs ≤ C) (hi : i < Q) (hd : d < 2*Q)
    (j : Fin s) : (site h C Q i d j).2.val = (i:ℤ) + h j * d := by
  have h₀ := hh j
  have h₁ : -(C:ℤ) ≤ h j := by omega
  have h₂ : h j ≤ (C:ℤ) := by omega
  have h₃ : (d:ℤ) < 2*Q := by exact_mod_cast hd
  have h₄ : (i:ℤ) < Q := by exact_mod_cast hi
  have he : (i:ℤ) + h j * d ∈ Icc (-(radius C Q:ℤ)) (radius C Q:ℤ) := by
    rw [mem_Icc]
    unfold radius
    push_cast
    constructor <;> nlinarith [Int.natCast_nonneg C,Int.natCast_nonneg d,Int.natCast_nonneg i]
  simp [site,he]

/-- One query reads all the positions arising from the same d. -/
def sites (h : Fin s → ℤ) (C Q i d : ℕ) : Finset (Letter s C Q) :=
  univ.image (site h C Q i d)

theorem sites_card (h : Fin s → ℤ) (C Q i d : ℕ) : #(sites h C Q i d) = s := by
  rw [sites,card_image_of_injective _ (site_inj _ _ _ _ _),card_univ,Fintype.card_fin]

/-- This is the only noncollision needed between queries at the same i. -/
theorem sites_disjoint (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hi : i < Q) (hd : d < 2*Q) (he : e < 2*Q) (hne : d ≠ e) :
    Disjoint (sites h C Q i d) (sites h C Q i e) := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  obtain ⟨k,_,hk⟩ := mem_image.mp hp'
  have hj : k = j := congrArg Prod.fst hk
  subst k
  have htail := congrArg (fun u : Letter s C Q => u.2.val) hk
  change (site h C Q i e j).2.val = (site h C Q i d j).2.val at htail
  rw [site_offset hh hi he,site_offset hh hi hd] at htail
  exact hne ((Int.natCast_inj.mp (mul_left_cancel₀ (hn j) (add_left_cancel htail))).symm)

theorem translated_identity {n : ℕ} {z : ℤ} (hn : 0 < translateN z n) (d : ℕ) :
    (↑(d*n):ℤ) + z*d = (↑(d * translateN z n):ℤ) := by
  unfold translateN at *
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem translateN_inj {z : ℤ} {m n : ℕ} (hm : 0 < translateN z m)
    (he : translateN z m = translateN z n) : m = n := by
  unfold translateN at *
  omega

end
end AffineElliott
end
