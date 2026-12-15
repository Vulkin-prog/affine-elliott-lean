module

public import AffineElliott.MassInsert

/-! # Ranked finite lists with zero padding in ℓ¹ -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Pad a finite list with zeroes. -/
def padded (l : List ℝ) : Profile :=
  ⟨fun i => l.getD i 0, (memℓp_gen_iff (by simp)).mpr (by
    apply summable_of_ne_finset_zero (s := range l.length)
    intro i hi
    have h : l.length ≤ i := le_of_not_gt (mt mem_range.mpr hi)
    simp [List.getD, List.getElem?_eq_none h])⟩

@[simp] theorem padded_val (l : List ℝ) (i : ℕ) : padded l i = l.getD i 0 := rfl

@[simp] theorem padded_nil : padded [] = 0 := by
  refine lp.ext (funext fun i => ?_)
  simp [List.getD]

theorem padded_norm (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) : ‖padded l‖ = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have h' := ih (fun b hb => h b (by simp [hb]))
    rw [profile_norm] at h' ⊢
    rw [(profile_sum _).tsum_eq_zero_add, List.sum_cons]
    simpa only [padded_val, List.getD_cons_zero, List.getD_cons_succ, abs_of_nonneg ha]
      using congrArg (a + ·) h'

theorem insertMass_padded_nil {x : ℝ} (hx : 0 ≤ x) : insertMass x (padded []) = padded [x] := by
  refine lp.ext (funext fun i => ?_)
  change max (massCarry x (padded []) i) (padded [] i) = padded [x] i
  have hzero (n : ℕ) : padded [] n = 0 := by simp
  cases i with
  | zero => rw [massCarry, hzero, max_eq_left hx, padded_val, List.getD_cons_zero]
  | succ n =>
    rw [massCarry, hzero, hzero, max_eq_right (min_le_right _ _), padded_val,
      List.getD_cons_succ, ← padded_val, hzero]

theorem insertMass_head (x a : ℝ) (l : List ℝ) : insertMass x (padded (a::l)) 0 = max x a := rfl

theorem insertMass_tail (x a : ℝ) (l : List ℝ) (n : ℕ) :
    insertMass x (padded (a::l)) (n+1) = insertMass (min x a) (padded l) n := by
  have h : massCarry x (padded (a::l)) (n+1) = massCarry (min x a) (padded l) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [massCarry] at ih ⊢; rw [ih]; rfl
  change max (massCarry x (padded (a :: l)) (n+1)) _ = _
  rw [h]
  rfl

theorem insertMass_sorted {x : ℝ} {l : List ℝ} (h : (x :: l).Pairwise (· ≥ ·))
    (hn : ∀ a ∈ x :: l, 0 ≤ a) : insertMass x (padded l) = padded (x::l) := by
  induction l generalizing x with
  | nil => exact insertMass_padded_nil (hn _ (by simp))
  | cons a l ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
    have ha : a ≤ x := hd a (by simp)
    have hi := ih ht (fun t ht => hn t (List.mem_cons_of_mem x ht))
    refine lp.ext (funext fun i => ?_)
    cases i with
    | zero => rw [insertMass_head, max_eq_left ha]; rfl
    | succ n => rw [insertMass_tail, min_eq_right ha, hi]; rfl

theorem insertMass_padded {x : ℝ} (hx : 0 ≤ x) {l : List ℝ} (h : l.Pairwise (· ≥ ·))
    (hn : ∀ a ∈ l, 0 ≤ a) :
    insertMass x (padded l) = padded (l.orderedInsert (· ≥ ·) x) := by
  induction l with
  | nil => simpa using insertMass_padded_nil hx
  | cons a l ih =>
    obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
    rw [List.orderedInsert_cons]
    split_ifs with ha
    · exact insertMass_sorted (List.pairwise_cons.mpr
        ⟨by simpa using And.intro ha (fun b hb => le_trans (hd b hb) ha), h⟩)
        (by rw [List.forall_mem_cons]; exact ⟨hx, hn⟩)
    · have hi := ih ht (fun b hb => hn b (List.mem_cons_of_mem a hb))
      refine lp.ext (funext fun i => ?_)
      have hxa : x ≤ a := le_of_not_ge ha
      cases i with
      | zero => rw [insertMass_head, max_eq_right hxa]; rfl
      | succ n => rw [insertMass_tail, min_eq_left hxa, hi]; rfl

def ranked (l : List ℝ) := padded (l.insertionSort (· ≥ ·))

@[simp] theorem ranked_nil : ranked [] = 0 := by simp [ranked]

theorem ranked_cons {x : ℝ} {l : List ℝ} (hx : 0 ≤ x) (hn : ∀ a ∈ l, 0 ≤ a) :
    ranked (x::l) = insertMass x (ranked l) := by
  unfold ranked
  rw [List.insertionSort_cons, insertMass_padded hx (List.pairwise_insertionSort _ _)
    (fun a ha => hn a ((List.mem_insertionSort _).mp ha))]

theorem ranked_perm {l r : List ℝ} (h : l.Perm r) : ranked l = ranked r :=
  congrArg padded (List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm)))

theorem ranked_norm {l : List ℝ} (hn : ∀ a ∈ l, 0 ≤ a) : ‖ranked l‖ = l.sum :=
  (padded_norm _ (fun _ ha => hn _ ((List.mem_insertionSort _).mp ha))).trans
    (List.perm_insertionSort _ _).sum_eq

theorem ranked_nonneg {l : List ℝ} (hn : ∀ a ∈ l, 0 ≤ a) (i : ℕ) : 0 ≤ ranked l i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := fun b hb => hn b (List.mem_cons_of_mem a hb)
    rw [ranked_cons (hn _ (by simp)) ht]
    exact (ih ht).trans (insertMass_ge _ _ _)

theorem ranked_append {l : List ℝ} (hn : ∀ a ∈ l, 0 ≤ a) {r : List ℝ} (hr : ∀ a ∈ r, 0 ≤ a)
    (i : ℕ) : ranked r i ≤ ranked (l ++ r) i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := fun b hb => hn b (List.mem_cons_of_mem a hb)
    rw [List.cons_append, ranked_cons (hn _ (by simp)) (by intro t h; exact (List.mem_append.mp h).elim (ht t) (hr t))]
    exact (ih ht).trans (insertMass_ge _ _ _)

theorem ranked_smul {l : List ℝ} (hn : ∀ a ∈ l, 0 ≤ a) {r : ℝ} (hr : 0 ≤ r) :
    ranked (l.map (fun x => r*x)) = r • ranked l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := fun b hb => hn b (List.mem_cons_of_mem a hb)
    have ha := hn a (by simp)
    rw [List.map_cons, ranked_cons (mul_nonneg hr ha) (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg hr (ht b hb)), ih ht, ranked_cons ha ht, insertMass_smul hr]

end
end AffineElliott
end
