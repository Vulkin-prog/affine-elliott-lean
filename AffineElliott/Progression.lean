module

public import AffineElliott.ShiftSampling

/-! # Exact extension of a weight and reindexing an affine progression -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {D a M : ℕ} {B b : ℤ} {w : ℕ → ℂ} {I : Finset ℕ}

/-- Put the original periodic weight on the desired progression and
zero off that progression. The Euclidean remainder handles either sign of B. -/
def progressionWeight (D : ℕ) (B : ℤ) (M : ℕ) (w : ℕ → ℂ) (x : ℕ) :=
  if (D:ℤ) ∣ (x:ℤ)-B then w ((((x:ℤ)-B)/D % M).toNat) else 0

theorem progression_weight (hD : 0 < D) (B : ℤ) (hw : Weight M w) :
    Weight (D*M) (progressionWeight D B M w) := by
  have hd : (D:ℤ) ≠ 0 := by omega
  constructor
  · intro x
    unfold progressionWeight
    rw [Nat.cast_add,Nat.cast_mul,add_sub_right_comm,Int.add_mul_ediv_left _ _ hd,Int.add_emod_right]
    simp only [Int.dvd_add_left (dvd_mul_right (D:ℤ) (M:ℤ))]
  · intro x
    unfold progressionWeight
    split
    · exact hw.2 _
    · simp

theorem lin_pos_eq {n : ℕ} (hn : 0 < lin D B n) : (lin D B n:ℤ) = D*(n:ℤ)+B := by
  unfold lin at *
  omega

theorem lin_progression {n : ℕ} (hn : 0 < lin D B n) : (D:ℤ) ∣ (lin D B n:ℤ)-B :=
  ⟨n,by rw [lin_pos_eq hn,add_sub_cancel_right]⟩

theorem progression_value (hD : 0 < D) (hw : Weight M w) {n : ℕ} (hn : 0 < lin D B n) :
    progressionWeight D B M w (lin D B n) = w n := by
  rw [progressionWeight,ite_eq_left (lin_progression hn),lin_pos_eq hn,add_sub_cancel_right,
    Int.mul_ediv_cancel_left _ (by omega),← Int.natCast_emod,Int.toNat_natCast,hw.1.map_mod_nat]

theorem lin_mono (D : ℕ) (B : ℤ) : Monotone (lin D B) := by
  intro m n h
  apply Int.toNat_le_toNat
  gcongr

theorem lin_strict_on (hD : 0 < D) {m n : ℕ} (hm : 0 < lin D B m)
    (he : lin D B m = lin D B n) : m = n := by
  have hn := he ▸ hm
  have hi := congrArg (Nat.cast : ℕ → ℤ) he
  rw [lin_pos_eq hm,lin_pos_eq hn] at hi
  exact Int.natCast_inj.mp (mul_left_cancel₀ (by omega : (D:ℤ) ≠ 0) (add_right_cancel hi))

/-- The endpoints of the image interval, with a default empty interval. -/
def leftCut (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  if h : I.Nonempty then lin D B (I.min' h) - 1 else 0

def rightCut (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  if h : I.Nonempty then lin D B (I.max' h) else 0

def progressionSpan (D : ℕ) (B : ℤ) (I : Finset ℕ) :=
  Ioc (leftCut D B I) (rightCut D B I)

theorem lin_mem (hp : ∀ n ∈ I, 0 < lin D B n) {n : ℕ} (hn : n ∈ I) :
    lin D B n ∈ progressionSpan D B I := by
  have h : I.Nonempty := ⟨n,hn⟩
  rw [progressionSpan,mem_Ioc,leftCut,rightCut,dite_eq_left h,dite_eq_left h]
  have hh := lin_mono D B (I.min'_le _ hn)
  exact ⟨by have := hp n hn; omega,lin_mono D B (I.le_max' _ hn)⟩

theorem span_ends {x : ℕ} (hx : x ∈ progressionSpan D B I) :
    ∃ m ∈ I, ∃ n ∈ I, lin D B m ≤ x ∧ x ≤ lin D B n := by
  by_cases h : I.Nonempty
  · rw [progressionSpan,mem_Ioc,leftCut,rightCut,dite_eq_left h,dite_eq_left h] at hx
    exact ⟨_,I.min'_mem h,_,I.max'_mem h,by omega⟩
  · simp [progressionSpan,leftCut,rightCut,h] at hx

theorem span_preimage (hD : 0 < D) (hp : ∀ n ∈ I, 0 < lin D B n)
    (hI : Set.OrdConnected (I:Set ℕ)) {x : ℕ} (hx : x ∈ progressionSpan D B I)
    (hd : (D:ℤ) ∣ (x:ℤ)-B) : ∃ n ∈ I, lin D B n = x := by
  obtain ⟨a,ha,b,hb,hax,hxb⟩ := span_ends hx
  obtain ⟨z,hz⟩ := hd
  have h₁ := lin_pos_eq (hp a ha)
  have h₂ := lin_pos_eq (hp b hb)
  have hd' : 0 < (D:ℤ) := by omega
  have hl : (a:ℤ) ≤ z := le_of_mul_le_mul_left (by omega) hd'
  have hr : z ≤ (b:ℤ) := le_of_mul_le_mul_left (by omega) hd'
  refine ⟨z.toNat,hI.out ha hb (Set.mem_Icc.mpr ⟨by omega,by omega⟩),?_⟩
  unfold lin
  rw [Int.toNat_of_nonneg (show 0 ≤ z by omega)]
  omega

/-- Sum reindexing with no change in normalization. -/
theorem progression_sum (hD : 0 < D) (hw : Weight M w) (hp : ∀ n ∈ I, 0 < lin D B n)
    (hI : Set.OrdConnected (I:Set ℕ)) (g : ℕ → ℂ) :
    (∑ x ∈ progressionSpan D B I, progressionWeight D B M w x * g x) =
      ∑ n ∈ I, w n * g (lin D B n) := by
  let P := fun x : ℕ => (D:ℤ) ∣ (x:ℤ)-B
  let J := (progressionSpan D B I).filter P
  have hJ : J = I.image (lin D B) := by
    ext x
    rw [mem_image]
    refine ⟨fun h => span_preimage hD hp hI (mem_filter.mp h).1 (mem_filter.mp h).2,?_⟩
    rintro ⟨n,hn,rfl⟩
    exact mem_filter.mpr ⟨lin_mem hp hn,lin_progression (hp n hn)⟩
  have hsub := sum_subset (f:=fun x => progressionWeight D B M w x * g x)
    (show J ⊆ progressionSpan D B I from filter_subset _ _) (fun x hx hn => by
      have he : ¬ P x := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
      rw [progressionWeight,ite_eq_right he,zero_mul])
  rw [← hsub,hJ,sum_image (show Set.InjOn (lin D B) (I:Set ℕ) from
    fun m hm n _ he => lin_strict_on hD (hp m hm) he)]
  exact sum_congr rfl fun n hn => by rw [progression_value hD hw (hp n hn)]

end
end AffineElliott
end
