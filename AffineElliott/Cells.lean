module

public import AffineElliott.RealWave

/-! # Real cells of a dyadic interval and their overlaps under integral shifts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {I J : Finset ℕ} {X x y t : ℝ} {n h : ℕ}

/-- Closed span of the cells with left endpoint in an integer interval. -/
def Cells (I : Finset ℕ) (x : ℝ) := ∃ n ∈ I, (n:ℝ) ≤ x ∧ x ≤ n+1

theorem InScale.card_le (hX : 1 ≤ X) (hI : InScale X I) : (I.card:ℝ) ≤ 2*X := by
  have hs : I ⊆ Ioc 0 ⌊2*X⌋₊ := by
    intro n hn
    exact mem_Ioc.mpr ⟨by exact_mod_cast hX.trans (hI.2 n hn).1,Nat.le_floor (hI.2 n hn).2⟩
  have he : I.card ≤ ⌊2*X⌋₊ := by simpa using card_le_card hs
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith))

theorem cell_left (hn : n ∈ I) : Cells I n := ⟨n,hn,le_rfl,by simp⟩

theorem cell_right (hn : n ∈ I) : Cells I (n+1) := ⟨n,hn,by simp,le_rfl⟩

theorem Cells.mono (hx : Cells I x) (h : I ⊆ J) : Cells J x := by
  obtain ⟨n,hn,e⟩ := hx
  exact ⟨n,h hn,e⟩

theorem Cells.bounds (hx : Cells I x) (hi : InScale X I) (hX : 1 ≤ X) :
    X ≤ x ∧ x ≤ 3*X := by
  obtain ⟨n,hn,l,r⟩ := hx
  exact ⟨(hi.2 n hn).1.trans l,by linarith [(hi.2 n hn).2]⟩

theorem InScale.between (hi : InScale X I) {m n j : ℕ} (hm : m ∈ I) (hn : n ∈ I)
    (h : m ≤ j) (e : j ≤ n) : j ∈ I := hi.1.out hm hn ⟨h,e⟩

theorem InScale.cells_between (hi : InScale X I) (hx : Cells I x) (hy : Cells I y)
    (h : x ≤ t) (e : t ≤ y) : Cells I t := by
  obtain ⟨m,hm,l,_⟩ := hx
  obtain ⟨n,hn,l',r⟩ := hy
  by_cases ht : (n:ℝ) ≤ t
  · exact ⟨n,hn,ht,e.trans r⟩
  have h' := l.trans h
  have ht' := (Nat.cast_nonneg m).trans h'
  have hh : ⌊t⌋₊ ≤ n :=
    Nat.cast_le.mp ((Nat.floor_le ht').trans (le_of_not_ge ht))
  exact ⟨⌊t⌋₊,hi.between hm hn (Nat.le_floor h') hh,Nat.floor_le ht',(Nat.lt_floor_add_one _).le⟩

theorem InScale.endpoints (hi : InScale X I) (h : I.Nonempty) :
    ∃ m n : ℕ, m < n ∧ I = Ico m n := by
  let m := I.min' h
  let n := I.max' h
  have hm : m ∈ I := min'_mem _ _
  have hn : n ∈ I := max'_mem _ _
  refine ⟨m,n+1,Nat.lt_succ_of_le (le_max' _ _ hm),?_⟩
  ext j
  rw [mem_Ico]
  exact ⟨fun hj => ⟨min'_le _ _ hj,Nat.lt_succ_of_le (le_max' _ _ hj)⟩,
    fun hj => hi.between hm hn hj.1 (Nat.le_of_lt_succ hj.2)⟩

theorem InScale.restrict (hi : InScale X I) (hs : J ⊆ I)
    (h : ∀ m ∈ J, ∀ n ∈ J, ∀ j, m ≤ j → j ≤ n → j ∈ J) : InScale X J :=
  ⟨⟨fun _ hm _ hn _ hj => h _ hm _ hn _ hj.1 hj.2⟩,fun n hn => hi.2 n (hs hn)⟩

theorem InScale.before (hi : InScale X I) (n : ℕ) :
    InScale X (I.filter fun j => j < n) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    hu.trans_lt (mem_filter.mp hj).2⟩

theorem InScale.after (hi : InScale X I) (n : ℕ) :
    InScale X (I.filter fun j => n ≤ j) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    (mem_filter.mp hi').2.trans hl⟩

def overlap (I : Finset ℕ) (h : ℕ) := I.filter fun n => n+h ∈ I

theorem InScale.overlap (hi : InScale X I) (h : ℕ) :
    InScale X (AffineElliott.overlap I h) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    hi.between (mem_filter.mp hi').2 (mem_filter.mp hj).2
      (Nat.add_le_add_right hl _) (Nat.add_le_add_right hu _)⟩

theorem overlap_cells (hx : Cells (overlap I h) x) : Cells I x ∧ Cells I (x+h) := by
  obtain ⟨n,hn,l,r⟩ := hx
  obtain ⟨a,b⟩ := mem_filter.mp hn
  exact ⟨⟨n,a,l,r⟩,⟨n+h,b,by push_cast; linarith,by push_cast; linarith⟩⟩

end
end AffineElliott
end
