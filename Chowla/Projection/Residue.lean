module

public import Chowla.Law.Deduction
public import Mathlib.Tactic.Linarith

/-! # Restricting real moments to a residue class

Products over widely separated translates are pairwise orthogonal.
Taking more and more such translates makes any bounded periodic
coefficient disappear. The real letters need not be signs.
-/
@[expose] public noncomputable section
open Finset
namespace Chowla.Law

variable {u : Cut} {f : ℕ → Obs} {g : Obs} {v : ℝ}

private theorem sum_square (hf : ∀ j, UnitBound (f j))
    (ho : ∀ i j, i ≠ j → I u 1 (fun X n => f i X n * f j X n) = 0) (D : ℕ) :
    I u 1 (fun X n => (∑ j ∈ range D, f j X n)^2) ≤ D := by
  let A := fun i j X n => f i X n * f j X n
  let B := fun i X n => ∑ j ∈ range D, A i j X n
  have hA (i j : ℕ) (_ : j ∈ range D) : Bdd (A i j) := (hf i).bdd.mul (hf j).bdd
  have hB (i : ℕ) (_ : i ∈ range D) : Bdd (B i) := bdd_sum _ _ (hA i)
  have e : (fun X n => (∑ j ∈ range D, f j X n)^2) =
      (fun X n => ∑ i ∈ range D, B i X n) := by
    funext X n
    simp only [sq,B,A,sum_mul_sum]
  rw [e,I_sum u _ _ _ hB]
  refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun i hi => ?_)).trans (by simp)
  unfold B
  rw [I_sum _ _ _ _ (hA i),sum_eq_single_of_mem i hi (fun j _ h => ho i j h.symm)]
  refine (le_abs_self _).trans ((I_abs_bound u _ (C := 1) ?_).trans (by simp))
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf i X n)).trans (hf i X n)

theorem orthogonal_constant (hf : ∀ j, UnitBound (f j))
    (ho : ∀ i j, i ≠ j → I u 1 (fun X n => f i X n * f j X n) = 0)
    (hg : UnitBound g) (he : ∀ j, I u 1 (fun X n => g X n * f j X n) = v) :
    v = 0 := by
  by_contra hv
  have hv' : 0 < v^2 := sq_pos_of_ne_zero hv
  obtain ⟨D,hD⟩ := exists_nat_gt (1/v^2)
  have hD' : 0 < (D:ℝ) := lt_trans (by positivity) hD
  let S := fun X n => ∑ j ∈ range D, f j X n
  have hS : Bdd S := bdd_sum _ _ (fun i _ => (hf i).bdd)
  have h := I_sq_le u 1 (hg.bdd.mul hS)
  rw [Nat.cast_one,one_mul] at h
  have h₁ := I_mono u 1 (hg.bdd.mul hS).sq hS.sq fun X n => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hg X n))
  have e : I u 1 (fun X n => g X n * S X n) = D * v := by
    unfold S
    simp only [mul_sum]
    rw [I_sum u 1 _ (fun j X n => g X n * f j X n)
      (fun j _ => hg.bdd.mul (hf j).bdd)]
    simp only [he,sum_const,card_range,nsmul_eq_mul]
  rw [e,mul_pow] at h
  have ht := h.trans (h₁.trans (sum_square hf ho D))
  nlinarith only [ht,mul_lt_mul_of_pos_left ((div_lt_iff₀ hv').mp hD) hD']

private def rows (s : Finset ℕ) (D i : ℕ) := s.image (fun j => i*D+j)

private lemma rows_disjoint {s : Finset ℕ} {D i j : ℕ} (hD : s.sup id < D) (he : i ≠ j) :
    Disjoint (rows s D i) (rows s D j) := by
  have h (k : ℕ) (hk : k ∈ s) : k < D := lt_of_le_of_lt (le_sup (f := id) hk) hD
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,e⟩ := mem_image.mp hw
  rcases lt_or_gt_of_ne he with hij|hji
  · have hx := Nat.mul_le_mul_right D hij
    rw [Nat.succ_mul] at hx
    have := h a ha
    omega
  · have hx := Nat.mul_le_mul_right D hji
    rw [Nat.succ_mul] at hx
    have := h b hb
    omega

/-- Periodic weights follow without a signed or vector-valued predictor. -/
theorem periodic_moment (u : Cut) (hc : ∀ s : Finset ℕ, s.Nonempty → correlation u s = 0)
    (s : Finset ℕ) (hs : s.Nonempty) (hg : UnitBound g)
    {P : ℕ} (hp : 0 < P) (hper : ∀ X n i, g X (n+i*P) = g X n) :
    I u 1 (fun X n => g X n * ∏ j ∈ s, u.y X (n+j)) = 0 := by
  let D := (s.sup id + 1)*P
  have hD : s.sup id < D := (Nat.le_mul_of_pos_right _ hp)
  let f := fun i X n => ∏ j ∈ rows s D i, u.y X (n+j)
  refine orthogonal_constant (u := u) (f := f) (fun i => u.unit_y.prod_shifts _) ?_ hg ?_
  · intro i j he
    have hn : (rows s D i ∪ rows s D j).Nonempty := (hs.image _).mono subset_union_left
    have h := hc _ hn
    simpa only [correlation,prod_union (rows_disjoint hD he),f] using h
  intro i
  have h := I_shift u 1 (hg.bdd.mul (u.unit_y.prod_shifts s).bdd) (i*D)
  have hi : Set.InjOn (fun j => i*D+j) (s : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_left_cancel e
  refine Eq.trans ?_ h
  congr 1
  funext X n
  have he : g X (n+i*D) = g X n := by unfold D; rw [← mul_assoc,hper]
  simp only [he,f,rows,prod_image hi,Nat.add_assoc]

end Chowla.Law
