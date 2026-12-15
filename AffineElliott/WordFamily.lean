module

public import AffineElliott.LocalGowers

/-! # Subexponential families of interval tests and a sliding window bound -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Only the first h values of a word are used. One may pad shorter
words by zeros. The centers need only be disk valued. -/
def WordNet (S : Finset (ℕ → ℂ)) (W : Set (ℕ → ℂ)) (h : ℕ) (η : ℝ) :=
  (∀ w ∈ S, ∀ j, ‖w j‖ ≤ 1) ∧
  ∀ w ∈ W, ∃ u ∈ S, ∀ j < h, ‖w j - u j‖ ≤ η

structure WordFamily where
  words : ℕ → Set (ℕ → ℂ)
  disk : ∀ h, ∀ w ∈ words h, ∀ j, ‖w j‖ ≤ 1
  clip : ∀ m, ∀ w ∈ words m, ∀ t h, t+h ≤ m →
    ∃ u ∈ words h, ∀ j < h, w (t+j) = u j
  entropy : ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c →
    ∀ᶠ h : ℕ in atTop, ∃ S : Finset (ℕ → ℂ),
      WordNet S (words h) h η ∧ (S.card:ℝ) ≤ exp (c*h)

def wordSum (f : ℕ → ℂ) (a m : ℕ) (w : ℕ → ℂ) :=
  ∑ j ∈ range m, w j * f (a+j)

def wordValues (W : WordFamily) (f : ℕ → ℂ) (a m : ℕ) : Set ℝ :=
  insert 0 {r | ∃ w ∈ W.words m, ‖wordSum f a m w‖ / m = r}

def blockWord (W : WordFamily) (f : ℕ → ℂ) (a m : ℕ) :=
  sSup (wordValues W f a m)

variable {f w : ℕ → ℂ} {W : WordFamily} {a m : ℕ}

theorem wordSum_bound (hf : ∀ x, ‖f x‖ ≤ 2) (hw : ∀ j, ‖w j‖ ≤ 1) (a m : ℕ) :
    ‖wordSum f a m w‖ ≤ 2*m := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 2 fun j _ => ?_).trans_eq ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hf _)
  · rw [card_range, nsmul_eq_mul, mul_comm]

theorem zero_mem_wordValues : 0 ∈ wordValues W f a m := Set.mem_insert _ _

theorem wordValues_le (hf : ∀ x, ‖f x‖ ≤ 2) : ∀ r ∈ wordValues W f a m, r ≤ 2 := by
  rintro r (rfl | ⟨u, hu, rfl⟩)
  · norm_num
  · by_cases hm : 0 < m
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (wordSum_bound hf (W.disk _ _ hu) _ _)
    · simp [Nat.eq_zero_of_not_pos hm]

theorem blockWord_bound (hf : ∀ x, ‖f x‖ ≤ 2) (W : WordFamily) (a m : ℕ) :
    blockWord W f a m ≤ 2 :=
  csSup_le ⟨0, zero_mem_wordValues⟩ (wordValues_le hf)

theorem blockWord_nonneg (hf : ∀ x, ‖f x‖ ≤ 2) (W : WordFamily) (a m : ℕ) :
    0 ≤ blockWord W f a m :=
  le_csSup ⟨2, fun _ hr => wordValues_le hf _ hr⟩ zero_mem_wordValues

theorem blockWord_ge (hf : ∀ x, ‖f x‖ ≤ 2) (hw : w ∈ W.words m) (a : ℕ) :
    ‖wordSum f a m w‖ / m ≤ blockWord W f a m :=
  le_csSup ⟨2, fun _ hr => wordValues_le hf _ hr⟩ (Set.mem_insert_of_mem _ ⟨w,hw,rfl⟩)

theorem blockWord_le {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u ∈ W.words m, ‖wordSum f a m u‖ / m ≤ L) : blockWord W f a m ≤ L := by
  refine csSup_le ⟨0, zero_mem_wordValues⟩ ?_
  rintro _ (rfl | ⟨u,hu,rfl⟩)
  · exact hL
  · exact h _ hu

theorem shift_range_bound {L : ℝ} (g : ℕ → ℂ) (hg : ∀ t, ‖g t‖ ≤ L) (m r : ℕ) :
    ‖(∑ t ∈ range m, g t) - ∑ t ∈ range m, g (t+r)‖ ≤ 2*r*L := by
  have h : (∑ t ∈ range m, g t) - (∑ t ∈ range m, g (t+r)) =
      (∑ t ∈ range r, g t) - ∑ t ∈ range r, g (m+t) := by
    rw [sub_eq_sub_iff_add_eq_add, ← sum_range_add]
    simp_rw [add_comm _ r]
    rw [← sum_range_add]
  have hsum (u : ℕ → ℂ) (hu : ∀ x, ‖u x‖ ≤ L) : ‖∑ t ∈ range r, u t‖ ≤ r*L :=
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ L fun x _ => hu x).trans_eq
      (by rw [card_range, nsmul_eq_mul]))
  rw [h]
  exact (norm_sub_le _ _).trans ((add_le_add (hsum g hg)
    (hsum (fun x => g (m+x)) fun x => hg _)).trans_eq (by ring))

theorem sliding_windows {g : ℕ → ℂ} (hg : ∀ x, ‖g x‖ ≤ 2) (m h : ℕ) :
    (h:ℝ) * ‖∑ t ∈ range m, g t‖ ≤
      4*h*h + ∑ t ∈ range m, ‖∑ r ∈ range h, g (t+r)‖ := by
  have hdiff : ‖∑ r ∈ range h, ((∑ t ∈ range m, g t) - ∑ t ∈ range m, g (t+r))‖ ≤
      4*h*h := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((4:ℝ)*h) fun r hr => ?_).trans_eq ?_)
    · have hr' : (r:ℝ) < h := by exact_mod_cast mem_range.mp hr
      exact (shift_range_bound g hg m r).trans (by linarith)
    · rw [card_range, nsmul_eq_mul]; ring
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm] at hdiff
  have htot := (norm_le_norm_sub_add _ _).trans (add_le_add hdiff
    (norm_sum_le (range m) (fun t => ∑ r ∈ range h, g (t+r))))
  rwa [norm_mul, Complex.norm_natCast] at htot

/-- Slide a short window through a word. The inequality remains valid
when the long interval is shorter than the window. -/
theorem blockWord_windows (hf : ∀ x, ‖f x‖ ≤ 2) (W : WordFamily)
    (a m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    blockWord W f a m * m ≤ (∑ t ∈ Ico a (a+m), blockWord W f t h) + 6*h := by
  let p := fun t => blockWord W f (a+t) h
  have hp (t) := blockWord_nonneg hf W (a+t) h
  have hm' : (0:ℝ) < m := by positivity
  have hh' : (0:ℝ) < h := by positivity
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← le_div_iff₀ hm']
  apply blockWord_le (div_nonneg (add_nonneg (sum_nonneg fun t _ => hp t) (by positivity)) hm'.le)
  intro u hu
  let g := fun t => u t * f (a+t)
  have hg (t) : ‖g t‖ ≤ 2 := by
    dsimp [g]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.disk _ _ hu _)).trans (hf _)
  have he := sum_except_right m h (fun t => ‖∑ r ∈ range h, g (t+r)‖) (fun t => h*p t)
    (2*h) (by positivity) (fun t => (norm_sum_le _ _).trans
      ((sum_le_card_nsmul _ _ 2 fun _ _ => hg _).trans_eq
        (by rw [card_range, nsmul_eq_mul, mul_comm])))
    (fun t => mul_nonneg hh'.le (hp t))
  have hb : ∀ t, t+h < m → ‖∑ r ∈ range h, g (t+r)‖ ≤ h*p t := by
    intro t ht
    obtain ⟨b,hb,hu'⟩ := W.clip _ u hu t h ht.le
    have hw : (∑ r ∈ range h, g (t+r)) = wordSum f (a+t) h b := by
      refine sum_congr rfl fun r hr => ?_
      dsimp [g]
      rw [hu' r (mem_range.mp hr), add_assoc]
    rw [hw, mul_comm]
    exact (div_le_iff₀ hh').mp (blockWord_ge hf hb _)
  specialize he hb
  rw [← mul_sum] at he
  apply div_le_div_of_nonneg_right _ hm'.le
  apply le_of_mul_le_mul_left _ hh'
  change (h:ℝ) * ‖∑ t ∈ range m, g t‖ ≤ h * ((∑ t ∈ range m, p t) + 6*h)
  linarith [sliding_windows hg m h]

end
end AffineElliott
end
