module

public import AffineElliott.Model

/-! # A finite covering inequality for nearby integer intervals -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Proximity includes both endpoints of the distance test. -/
def BlockNear (C : ℝ) (x a m : ℕ) :=
  ∃ y ∈ Ico a (a+m), |(x:ℝ)-y| ≤ C*m

/-- The family of intervals in the local supremum, represented by left
endpoint and cardinality. -/
def AdmissibleBlock (I : Finset ℕ) (H : ℕ) (C : ℝ) (x a m : ℕ) :=
  0 < m ∧ H ≤ m ∧ Ico a (a+m) ⊆ I ∧ BlockNear C x a m

def blockBand (C : ℝ) (a m : ℕ) :=
  Ico (a - (⌈C⌉₊+2)*m) (a + (⌈C⌉₊+2)*m)

def bandFactor (C : ℝ) : ℝ := 2 * ((⌈C⌉₊:ℝ) + 2)

theorem bandFactor_pos (C : ℝ) : 0 < bandFactor C := by
  unfold bandFactor
  positivity

theorem blockBand_card (C : ℝ) (a m : ℕ) :
    ((blockBand C a m).card : ℝ) ≤ bandFactor C * m := by
  unfold blockBand bandFactor
  rw [Nat.card_Ico]
  have h : a + (⌈C⌉₊+2)*m - (a - (⌈C⌉₊+2)*m) ≤ 2 * ((⌈C⌉₊+2)*m) := by omega
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using
    (Nat.cast_le (α := ℝ)).mpr h

theorem blockBand_contains {C : ℝ} {a m b n x : ℕ}
    (h : BlockNear C x b n) (hn : n ≤ m)
    (hint : ∃ z ∈ Ico b (b+n), z ∈ Ico a (a+m)) : x ∈ blockBand C a m := by
  obtain ⟨y, hy, hxy⟩ := h
  obtain ⟨z, hz, hz'⟩ := hint
  rw [mem_Ico] at hy hz hz'
  have hl : |(x:ℝ)-y| ≤ (↑(⌈C⌉₊*m):ℝ) := by
    rw [Nat.cast_mul]
    exact hxy.trans (mul_le_mul (Nat.le_ceil _) (Nat.cast_le.mpr hn) (by positivity) (by positivity))
  have hx1 : y ≤ x+⌈C⌉₊*m := by
    exact_mod_cast (show (y:ℝ) ≤ x+↑(⌈C⌉₊*m) by linarith [(abs_le.mp hl).1])
  have hx2 : x ≤ y+⌈C⌉₊*m := by
    exact_mod_cast (show (x:ℝ) ≤ y+↑(⌈C⌉₊*m) by linarith [(abs_le.mp hl).2])
  rw [blockBand, mem_Ico, add_mul, two_mul]
  omega

/-- Choose a longest witness and remove its dilated band. Remaining
witnesses are disjoint from the chosen interval. -/
theorem nearby_weak_bound {C μ : ℝ} (hμ : 0 ≤ μ) (p : ℕ → ℝ)
    (hp : ∀ t, 0 ≤ p t) (I S : Finset ℕ)
    (hw : ∀ x ∈ S, ∃ a m, BlockNear C x a m ∧ Ico a (a+m) ⊆ I ∧
      μ*m ≤ ∑ t ∈ Ico a (a+m), p t) :
    μ * S.card ≤ bandFactor C * ∑ t ∈ I, p t := by
  induction S using Finset.strongInductionOn generalizing I with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · choose! a m ha using hw
      obtain ⟨x, hx, hmax⟩ := exists_max_image S m hS
      let J := Ico (a x) (a x+m x)
      let T := S ∩ blockBand C (a x) (m x)
      have hT : T ⊆ S := inter_subset_left
      have hxT : x ∈ T := by
        obtain ⟨y, hy, _⟩ := (ha x hx).1
        exact mem_inter.mpr ⟨hx, blockBand_contains (ha x hx).1 le_rfl ⟨y, hy, hy⟩⟩
      have hss : S \ T ⊂ S :=
        (ssubset_iff_of_subset sdiff_subset).mpr ⟨x, hx, fun h => (mem_sdiff.mp h).2 hxT⟩
      have hJ : J ⊆ I := (ha x hx).2.1
      have hrec : μ * (S \ T).card ≤ bandFactor C * ∑ t ∈ I \ J, p t := by
        apply ih _ hss
        intro y hy
        obtain ⟨hy, hyT⟩ := mem_sdiff.mp hy
        obtain ⟨hnear, hsub, hsum⟩ := ha y hy
        refine ⟨a y, m y, hnear, fun t ht => mem_sdiff.mpr ⟨hsub ht, ?_⟩, hsum⟩
        exact fun htJ => hyT (mem_inter.mpr ⟨hy,
          blockBand_contains hnear (hmax y hy) ⟨t, ht, htJ⟩⟩)
      have hmain : μ * T.card ≤ bandFactor C * ∑ t ∈ J, p t := by
        calc
          _ ≤ μ * (bandFactor C * m x) :=
            mul_le_mul_of_nonneg_left
              ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
                (blockBand_card C (a x) (m x))) hμ
          _ = bandFactor C * (μ * m x) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ha x hx).2.2 (bandFactor_pos _).le
      have h := add_le_add hrec hmain
      rw [← mul_add, ← mul_add, ← Nat.cast_add, card_sdiff_add_card_eq_card hT, sum_sdiff hJ] at h
      exact h
    · rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (bandFactor_pos _).le (sum_nonneg fun t _ => hp t)

/-- Include zero to implement the empty-family convention. -/
def localValues (I : Finset ℕ) (H : ℕ) (C : ℝ) (F : ℕ → ℕ → ℝ) (x : ℕ) : Set ℝ :=
  insert 0 {r | ∃ a m, AdmissibleBlock I H C x a m ∧ F a m = r}

def localSup (I : Finset ℕ) (H : ℕ) (C : ℝ) (F : ℕ → ℕ → ℝ) (x : ℕ) :=
  sSup (localValues I H C F x)

variable {I : Finset ℕ} {H : ℕ} {C : ℝ} {F : ℕ → ℕ → ℝ} {x : ℕ}

theorem zero_mem_localValues : 0 ∈ localValues I H C F x := Set.mem_insert _ _

theorem localValues_le {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L) :
    ∀ r ∈ localValues I H C F x, r ≤ L := by
  rintro r (rfl | ⟨a,m,hm,rfl⟩)
  · exact hL
  · exact h a m hm

theorem localSup_le {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L) :
    localSup I H C F x ≤ L :=
  csSup_le ⟨0, zero_mem_localValues⟩ (localValues_le hL h)

theorem localSup_nonneg {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L) :
    0 ≤ localSup I H C F x :=
  le_csSup ⟨L, fun _ hr => localValues_le hL h _ hr⟩ zero_mem_localValues

theorem localSup_ge {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L)
    {a m : ℕ} (ha : AdmissibleBlock I H C x a m) : F a m ≤ localSup I H C F x :=
  le_csSup ⟨L, fun _ hr => localValues_le hL h _ hr⟩
    (Set.mem_insert_of_mem _ ⟨a,m,ha,rfl⟩)

theorem localSup_witness {δ : ℝ} (hδ : 0 ≤ δ) (h : δ < localSup I H C F x) :
    ∃ a m, AdmissibleBlock I H C x a m ∧ δ < F a m := by
  obtain ⟨r, hr, hx⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_localValues⟩ h
  rcases hr with rfl | ⟨a,m,ha,rfl⟩
  · exact (not_lt.mpr hδ hx).elim
  · exact ⟨a,m,ha,hx⟩

theorem localSup_sum_bound {δ L μ : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hμ : 0 < μ)
    (p : ℕ → ℝ) (hp : ∀ t, 0 ≤ p t)
    (h : ∀ x ∈ I, ∀ a m, AdmissibleBlock I H C x a m → F a m ≤ L)
    (hbig : ∀ x ∈ I, ∀ a m, AdmissibleBlock I H C x a m → δ < F a m →
      μ*m ≤ ∑ t ∈ Ico a (a+m), p t) :
    (∑ x ∈ I, localSup I H C F x) ≤ I.card * δ + L * bandFactor C / μ * ∑ t ∈ I, p t := by
  let S := I.filter fun x => δ < localSup I H C F x
  have hS : S ⊆ I := filter_subset _ _
  have hweak : μ * S.card ≤ bandFactor C * ∑ t ∈ I, p t := by
    apply nearby_weak_bound hμ.le p hp
    intro x hx
    obtain ⟨hx, hhigh⟩ := mem_filter.mp hx
    obtain ⟨a,m,ha,hf⟩ := localSup_witness hδ hhigh
    exact ⟨a,m,ha.2.2.2,ha.2.2.1,hbig x hx a m ha hf⟩
  rw [← sum_sdiff hS]
  apply add_le_add
  · refine (sum_le_card_nsmul _ _ δ fun x hx => le_of_not_gt fun he =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, he⟩)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) hδ
  · refine (sum_le_card_nsmul _ _ L fun x hx => localSup_le hL (h x (hS hx))).trans ?_
    rw [nsmul_eq_mul, div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith [mul_le_mul_of_nonneg_left hweak hL]

end
end AffineElliott
end
