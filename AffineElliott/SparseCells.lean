module

public import AffineElliott.Cells

/-! # Controlling the loss from a sparse set of real exceptional points -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {I J : Finset ℕ} {bad : ℝ → Prop} {f : ℕ → ℂ} {X r E : ℝ}

def SeparatedPoints (x : Fin k → ℝ) (r : ℝ) :=
  ∀ i j, i ≠ j → r ≤ |x i - x j|

def SparseCells (I : Finset ℕ) (bad : ℝ → Prop) (r : ℝ) (k : ℕ) :=
  ∀ x : Fin k → ℝ, (∀ i, Cells I (x i) ∧ bad (x i)) → SeparatedPoints x r → False

theorem SparseCells.tail (hs : SparseCells I bad r (k+1)) (h : J ⊆ I)
    {t : ℝ} (ht : Cells I t) (hb : bad t) (he : ∀ y, Cells J y → t+r ≤ y) :
    SparseCells J bad r k := by
  intro x hx hh
  have hd (i) : r ≤ |x i - t| := (by linarith [he _ (hx i).1] : r ≤ x i-t).trans (le_abs_self _)
  apply hs (Fin.cons t x)
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨ht,hb⟩
    | succ i => exact ⟨(hx i).1.mono h,(hx i).2⟩
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · contradiction
  · rw [abs_sub_comm]
    exact hd _
  · exact hd _
  · exact hh _ _ (fun e => hij (congrArg Fin.succ e))

theorem sparse_step (hi : InScale X I) (hr : 0 ≤ r)
    (hs : SparseCells I bad r (k+1))
    (hb : ∃ x, Cells I x ∧ bad x) :
    ∃ A B C : Finset ℕ, A ⊆ I ∧ B ⊆ I ∧ C ⊆ I ∧ InScale X A ∧ InScale X C ∧
      (∀ x, Cells A x → ¬ bad x) ∧ (B.card:ℝ) ≤ r+2 ∧ SparseCells C bad r k ∧
      ∀ g : ℕ → ℂ, ∑ i ∈ I, g i = (∑ i ∈ A, g i) + (∑ i ∈ B, g i) + ∑ i ∈ C, g i := by
  let S := I.filter fun n : ℕ => ∃ x : ℝ, (n:ℝ) ≤ x ∧ x ≤ n+1 ∧ bad x
  have hn : S.Nonempty := by
    obtain ⟨x,⟨n,hn,l,u⟩,h⟩ := hb
    exact ⟨n,mem_filter.mpr ⟨hn,x,l,u,h⟩⟩
  let n := S.min' hn
  obtain ⟨hm,t,l,u,h⟩ := mem_filter.mp (show n ∈ S from min'_mem _ _)
  let m := n+⌈r⌉₊+1
  let A := I.filter fun j => j < n
  let J := I.filter fun j => n ≤ j
  let B := J.filter fun j => j < m
  let C := J.filter fun j => m ≤ j
  have hj : J ⊆ I := filter_subset _ _
  have hc : C ⊆ I := (filter_subset _ _).trans hj
  refine ⟨A,B,C,filter_subset _ _,(filter_subset _ _).trans hj,hc,hi.before _,(hi.after _).after _,
    ?_,?_,hs.tail hc ⟨n,hm,l,u⟩ h ?_,?_⟩
  · rintro x ⟨i,hi',a,b⟩ hh
    have he := mem_filter.mp hi'
    exact (not_le.mpr he.2) (min'_le S i (mem_filter.mpr ⟨he.1,x,a,b,hh⟩))
  · have e : B ⊆ Ico n m := fun j hj =>
      mem_Ico.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
    apply (Nat.cast_le.mpr (card_le_card e)).trans
    rw [Nat.card_Ico,show m-n = ⌈r⌉₊+1 by unfold m; omega,Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hr]
  · rintro y ⟨j,hj,a,_⟩
    have e : (n:ℝ)+⌈r⌉₊+1 ≤ j := by exact_mod_cast (mem_filter.mp hj).2
    linarith [Nat.le_ceil r]
  · intro g
    have he := sum_filter_add_sum_filter_not I (fun j => j < n) g
    have e := sum_filter_add_sum_filter_not J (fun j => j < m) g
    simp only [not_lt] at he e
    rw [add_assoc,show (∑ i ∈ B, g i) + ∑ i ∈ C, g i = ∑ i ∈ J, g i from e]
    exact he.symm

theorem sparse_sum (hi : InScale X I) (hr : 0 ≤ r) (he : 0 ≤ E)
    (hs : SparseCells I bad r k) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hg : ∀ J ⊆ I, InScale X J → (∀ x, Cells J x → ¬bad x) → ‖∑ n ∈ J, f n‖ ≤ E) :
    ‖∑ n ∈ I, f n‖ ≤ k*(E+(r+2)) := by
  induction k generalizing I with
  | zero =>
    exact (hs Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).elim
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases hb : ∃ x, Cells I x ∧ bad x
    · obtain ⟨A,B,C,ha,_,hc,hi',hc',h₁,h₂,h₃,h⟩ := sparse_step hi hr hs hb
      rw [h f,add_comm _ (E+(r+2))]
      apply (norm_add_le _ _).trans
      refine add_le_add ((norm_add_le _ _).trans (add_le_add (hg A ha hi' h₁) ?_))
        (ih hc' h₃ fun J hJ => hg J (hJ.trans hc))
      exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1
        (fun i _ => hf i)).trans (by simpa using h₂))
    push Not at hb
    exact (hg I (Subset.refl _) hi hb).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ r+2)).trans (le_add_of_nonneg_left (by positivity)))

end
end AffineElliott
end
