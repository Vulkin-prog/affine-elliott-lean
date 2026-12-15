module

public import AffineElliott.WeakInverse
public import AffineElliott.Subtraction

/-! # Replacing one or more sites using prefix moments -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X : ℕ → ℝ}
    {w : ℕ → ℕ → ℂ} {I : ℕ → Finset ℕ}

/-- Replace the entries in S by the entries of G. -/
def hybrid (S : Finset (Fin k)) (F G : Fin k → ℕ → ℂ) (j : Fin k) :=
  if j ∈ S then G j else F j

def stepEntry (S : Finset (Fin k)) (j : Fin k) (F G : Fin k → ℕ → ℂ)
    (l : Fin k) (n : ℕ) :=
  if l = j then (F l n - G l n)/2 else hybrid S F G l n

theorem joint_step (a : Fin k → ℕ) (b : Fin k → ℤ) (w : ℕ → ℂ) (I : Finset ℕ)
    (S : Finset (Fin k)) (j : Fin k) (hj : j ∉ S) (F G : Fin k → ℕ → ℂ) :
    joint a b (hybrid S F G) w I - joint a b (hybrid (insert j S) F G) w I =
      2*joint a b (stepEntry S j F G) w I := by
  unfold joint
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  let x (l : Fin k) := lin (a l) (b l) n
  have he : ∏ l ∈ univ.erase j, hybrid (insert j S) F G l (x l) =
      ∏ l ∈ univ.erase j, hybrid S F G l (x l) := by
    exact prod_congr rfl fun l hl => by simp [hybrid,(mem_erase.mp hl).1]
  have he' : ∏ l ∈ univ.erase j, stepEntry S j F G l (x l) =
      ∏ l ∈ univ.erase j, hybrid S F G l (x l) := by
    exact prod_congr rfl fun l hl => by simp [stepEntry,(mem_erase.mp hl).1]
  rw [← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul _ (fun l => hybrid (insert j S) F G l (x l))
    (mem_univ j),← prod_erase_mul _ (fun l => stepEntry S j F G l (x l)) (mem_univ j),he,he']
  simp only [stepEntry,hybrid,hj,mem_insert,true_or,ite_true,ite_false,x]
  ring

theorem replace_sites (ha : Forms a b) (hM : 0 < M) (hX : Tendsto X atTop atTop)
    (hI : ∀ i, InScale (X i) (I i)) (hw : ∀ i, Weight M (w i))
    {F G ω : ℕ → Fin k → ℕ → ℂ}
    (hF : ∀ i j n, ‖F i j n‖ ≤ 1) (hG : ∀ i j n, ‖G i j n‖ ≤ 1)
    (hf : ∀ j, FixedDilations (fun i => F i j) (fun i => ω i j))
    (hg : ∀ j, FixedDilations (fun i => G i j) (fun i => ω i j))
    (hm : ∀ j, PrefixMoments X (fun i n => (F i j n - G i j n)/2)) :
    Tendsto (fun i => (joint a b (F i) (w i) (I i) - joint a b (G i) (w i) (I i)) /
      (X i:ℂ)) atTop (𝓝 0) := by
  have aux (S : Finset (Fin k)) : Tendsto (fun i => (joint a b (F i) (w i) (I i) -
      joint a b (hybrid S (F i) (G i)) (w i) (I i)) / (X i:ℂ)) atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (i : ℕ) : hybrid ∅ (F i) (G i) = F i := by ext; simp [hybrid]
      simp [he]
    | @insert j S hj ih =>
      let B (i : ℕ) := stepEntry S j (F i) (G i)
      have hb (i l n) : ‖B i l n‖ ≤ 1 := by
        by_cases h : l = j
        · simp only [B,stepEntry,h,ite_true]
          exact tested_bound (v:=F i j n) (a:=1) (w:=G i j n)
            (by rw [one_mul]) norm_one.le (hF _ _ _) (hG _ _ _)
        by_cases e : l ∈ S
        · simpa only [B,stepEntry,hybrid,ite_eq_right h,ite_eq_left e] using hG i l n
        simpa only [B,stepEntry,hybrid,ite_eq_right h,ite_eq_right e] using hF i l n
      have he (l) : FixedDilations (fun i => B i l) (fun i => ω i l) := by
        intro d hd
        filter_upwards [hf l d hd,hg l d hd] with i h₁ h₂
        refine ⟨h₁.1,fun n hn => ?_⟩
        simp only [B,stepEntry,hybrid]
        split
        · rw [h₁.2 _ hn,h₂.2 _ hn]; ring
        split
        · exact h₂.2 _ hn
        exact h₁.2 _ hn
      have ht : PrefixMoments X (fun i => B i j) := by
        have h : (fun i => B i j) = (fun i n => (F i j n - G i j n)/2) := by
          funext i n
          simp [B,stepEntry]
        rw [h]
        exact hm j
      have hv := joint_vanish ha hM hX hI hw hb he j ht
      have hh := ih.add (hv.const_mul 2)
      rw [mul_zero,add_zero] at hh
      refine hh.congr' (Eventually.of_forall fun i => ?_)
      dsimp only [B]
      rw [← mul_div_assoc,← joint_step a b (w i) (I i) S j hj]
      ring
  have he (i : ℕ) : hybrid univ (F i) (G i) = G i := by ext; simp [hybrid]
  simpa only [he] using aux univ

end
end AffineElliott
end
