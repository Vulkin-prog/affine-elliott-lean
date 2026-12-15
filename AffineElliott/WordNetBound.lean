module

public import AffineElliott.WordFamily
public import AffineElliott.SeparatedMoments

/-! # Simultaneous control of complex words by exponential sums on separated classes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- The positions congruent to r modulo D in a word of length Dm. -/
def classPositions (D m : ℕ) (r : Fin D) (j : Fin m) := D*j.val + r.val

theorem classPositions_gap (D m : ℕ) (r : Fin D) : ShiftGap D (classPositions D m r) := by
  have step (i j : Fin m) (h : i.val < j.val) :
      classPositions D m r i + D ≤ classPositions D m r j := by
    have hh := Nat.mul_le_mul_left D (show i.val+1 ≤ j.val from h)
    rw [mul_add, mul_one] at hh
    unfold classPositions
    omega
  intro i j hij
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).imp (step i j) (step j i)

theorem classPositions_sum (f : ℕ → ℂ) (D m : ℕ) :
    (∑ j ∈ range (D*m), f j) = ∑ r : Fin D, ∑ j : Fin m, f (classPositions D m r j) := by
  unfold classPositions
  rw [sum_comm]
  have hr (n : ℕ) := Fin.sum_univ_eq_sum_range (fun l => f (n+l)) D
  simp_rw [hr]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ l ∈ range D, f (D*j+l))]
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

def quarterTurn (e : Bool × Bool) : ℂ :=
  (if e.1 then -1 else 1) * (if e.2 then Complex.I else 1)

theorem quarterTurn_norm (e : Bool × Bool) : ‖quarterTurn e‖ = 1 := by
  rcases e with ⟨u,v⟩
  cases u <;> cases v <;> simp [quarterTurn]

theorem quarterTurn_bound {z : ℂ} {L : ℝ}
    (h : ∀ e, (quarterTurn e * z / 2).re ≤ L) : ‖z‖ ≤ 4*L := by
  have h₁ := h (false,false)
  have h₂ := h (true,false)
  have h₃ := h (false,true)
  have h₄ := h (true,true)
  simp [quarterTurn] at h₁ h₂ h₃ h₄
  have hR : |z.re| ≤ 2*L := abs_le.mpr ⟨by linarith,by linarith⟩
  have hI : |z.im| ≤ 2*L := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z]

abbrev WordQuery (S : Finset (ℕ → ℂ)) (D : ℕ) := S × Fin D × Bool × Bool

def queryWeight {S : Finset (ℕ → ℂ)} {D : ℕ} (m : ℕ) (q : WordQuery S D) (j : Fin m) :=
  quarterTurn q.2.2 * q.1.val (classPositions D m q.2.1 j) / 2

def wordScore (S : Finset (ℕ → ℂ)) (D m : ℕ) (δ : ℝ) (f : ℕ → ℂ) (x : ℕ) :=
  ∑ q : WordQuery S D, exp ((∑ j : Fin m,
    (queryWeight m q j * f (x + classPositions D m q.2.1 j)).re) * δ)

variable {S : Finset (ℕ → ℂ)} {W : WordFamily} {D m : ℕ} {δ : ℝ} {f : ℕ → ℂ} {x : ℕ}

theorem wordScore_nonneg : 0 ≤ wordScore S D m δ f x :=
  sum_nonneg fun _ _ => (exp_pos _).le

theorem queryWeight_bound (hs : ∀ w ∈ S, ∀ j, ‖w j‖ ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 2)
    (m : ℕ) (q : WordQuery S D) (j : Fin m) (n : ℕ) :
    ‖queryWeight m q j * f n‖ ≤ 1 := by
  simp only [queryWeight, norm_mul, norm_div, quarterTurn_norm, one_mul, Complex.norm_ofNat]
  refine (mul_le_mul (div_le_div_of_nonneg_right (hs _ q.1.property _) (by norm_num : (0:ℝ) ≤ 2))
    (hf n) (norm_nonneg _) (by norm_num)).trans_eq ?_
  norm_num

theorem wordScore_control (hδ : 0 < δ) (hl : wordScore S D m δ f x ≤ exp (m*δ^2))
    (w : ℕ → ℂ) (hw : w ∈ S) : ‖wordSum f x (D*m) w‖ ≤ 4*δ*↑(D*m) := by
  rw [wordSum, classPositions_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (4*(m*δ)) fun r _ => ?_).trans_eq ?_)
  · apply quarterTurn_bound
    intro e
    let q : WordQuery S D := (⟨w,hw⟩,r,e)
    have he : exp ((∑ j : Fin m,
        (queryWeight m q j * f (x + classPositions D m q.2.1 j)).re) * δ)
        ≤ wordScore S D m δ f x :=
      single_le_sum (f := fun p : WordQuery S D => exp ((∑ j : Fin m,
        (queryWeight m p j * f (x + classPositions D m p.2.1 j)).re) * δ))
          (fun _ _ => (exp_pos _).le) (mem_univ q)
    have he' := exp_le_exp.mp (he.trans hl)
    rw [mul_sum, sum_div, Complex.re_sum]
    have heq : (∑ j : Fin m,
        (quarterTurn e * (w (classPositions D m r j) * f (x+classPositions D m r j))/2).re) =
        ∑ j : Fin m, (queryWeight m q j * f (x + classPositions D m q.2.1 j)).re := by
      refine sum_congr rfl fun j _ => congrArg Complex.re ?_
      dsimp [queryWeight, q]
      ring
    rw [heq]
    exact le_of_mul_le_mul_right (he'.trans_eq (by ring)) hδ
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

theorem wordSum_net_error (hf : ∀ x, ‖f x‖ ≤ 2) {w u : ℕ → ℂ} {h : ℕ}
    (hne : ∀ j < h, ‖w j-u j‖ ≤ δ) (x : ℕ) :
    ‖wordSum f x h w - wordSum f x h u‖ ≤ 2*δ*h := by
  rw [wordSum, wordSum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (δ*2) fun j hj => ?_).trans_eq ?_)
  · rw [← sub_mul, norm_mul]
    have he := hne j (mem_range.mp hj)
    exact mul_le_mul he (hf _) (norm_nonneg _) ((norm_nonneg _).trans he)
  · rw [card_range, nsmul_eq_mul]; ring

theorem blockWord_score (hf : ∀ x, ‖f x‖ ≤ 2) (hD : 0 < D) (hm : 0 < m)
    (hδ : 0 < δ) (hs : WordNet S (W.words (D*m)) (D*m) δ) (x : ℕ) :
    blockWord W f x (D*m) ≤
       6*δ + 2 / exp (m*δ^2) * wordScore S D m δ f x := by
  by_cases hl : wordScore S D m δ f x ≤ exp (m*δ^2)
  · refine le_trans (b := 6*δ) ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity)
      wordScore_nonneg))
    apply blockWord_le (by positivity)
    intro w hw
    obtain ⟨u,hu,hwu⟩ := hs.2 w hw
    rw [div_le_iff₀ (by positivity)]
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add (wordSum_net_error hf hwu x) (wordScore_control hδ hl u hu)).trans_eq (by ring))
  · refine (blockWord_bound hf _ _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hl) (by norm_num)

end
end AffineElliott
end
