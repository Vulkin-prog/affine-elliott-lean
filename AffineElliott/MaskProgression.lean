module

public import AffineElliott.CutoffSharp

/-! # One obstruction at every site of an affine system -/
open Real Finset Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott.Frequency
@[expose] public section

variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {B X Y : ℝ} {Q m D : ℕ}

theorem positive_start (ha : ∀ j, 0 < a j) (b : Fin k → ℤ) :
    ∃ m : ℕ, 0 < m ∧ ∀ j, 0 < lin (a j) (b j) m := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ j, 0 < lin (a j) (b j) m := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [eventually_gt_atTop (b j).natAbs] with m hm
    have ho := Nat.le_mul_of_pos_left m (ha j)
    have h' : (m:ℤ) ≤ (a j:ℤ)*m := by exact_mod_cast ho
    unfold lin
    omega
  exact ((eventually_gt_atTop 0).and h).exists

theorem translate {a m : ℕ} {b : ℤ} (h : 0 < lin a b m) (l : ℕ) :
    lin a b (m+l) = lin a b m + a*l := by
  unfold lin at *
  rw [Nat.cast_add,mul_add,add_right_comm]
  rw [← Nat.cast_mul]
  omega

theorem square_bound (a : Fin k → ℕ) (D : Fin k → ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ j, ∀ l : ℕ, (l:ℝ) ≤ X → (D j:ℝ) + a j*(l:ℝ) ≤ X^2 := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop ((a j:ℝ)+1),eventually_ge_atTop (D j:ℝ)]
    with X hx hd l hl
  have hp : 0 ≤ X := (Nat.cast_nonneg _).trans hd
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (a j)),
    mul_le_mul_of_nonneg_right hx hp]

theorem survives (hb : 0 ≤ Y) (hd : 0 < D) (hB : (D:ℝ) ≤ B)
    (hq : ∀ p ∈ primes Y, p ∣ Q) (d r : ℕ)
    (hx : ((D + d * (Q*r):ℕ):ℝ) ≤ X^2) :
    mask B Y (X^2) (D + d * (Q*r)) = 1 := by
  refine ite_eq_left ?_
  intro p hp hp'
  have hle := Nat.le_of_dvd (by omega) hp'
  refine ⟨(Nat.cast_le.mpr hle).trans hx,?_⟩
  by_cases h : Y < p
  · exact Or.inr h
  have hdv := hq p ((primes_mem hb).mpr ⟨hp,le_of_not_gt h⟩)
  have hdiv : p ∣ D := (Nat.dvd_add_left (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left hdv r) d)).mp hp'
  exact Or.inl ((Nat.cast_le.mpr (Nat.le_of_dvd hd hdiv)).trans hB)

/-- A lower bound for the number of terms of m + Qℕ in [1,X].
The factor four leaves room for both endpoints. -/
theorem many (hm : 0 < m) (hQ : 0 < Q) :
    ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ, s ⊆ Icc 1 ⌊X⌋₊ ∧
      (∀ n ∈ s, ∃ r : ℕ, n = m + Q*r) ∧ (1/(4*Q:ℝ))*X ≤ s.card := by
  filter_upwards [eventually_ge_atTop (2*m:ℝ),eventually_ge_atTop (4*Q:ℝ)]
    with X hm' hQ'
  let N := ⌊X/(2*Q:ℝ)⌋₊
  let s := (range N).image (fun r => m+Q*r)
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hx := (show (0:ℝ) < 4*Q by positivity).trans_le hQ'
  have hi : Function.Injective (fun r => m+Q*r) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel h)
  refine ⟨s,?_,?_,?_⟩
  · intro n hn
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    have hle : (r:ℝ) ≤ X/(2*Q:ℝ) :=
      (Nat.cast_le.mpr (mem_range.mp hr).le).trans (Nat.floor_le (by positivity))
    push_cast
    linarith [(le_div_iff₀ (by positivity : (0:ℝ)<2*Q)).mp hle]
  · intro n hn
    obtain ⟨r,_,hr⟩ := mem_image.mp hn
    exact ⟨r,hr.symm⟩
  · rw [show s.card = N from (card_image_of_injective _ hi).trans (card_range N)]
    have hu := Nat.lt_floor_add_one (X/(2*Q:ℝ))
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2*Q)] at hu
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    unfold N
    linarith

theorem entry_nonneg (a : Fin k → ℕ) (b : Fin k → ℤ) (B Y U : ℝ) (n : ℕ) :
    0 ≤ (entry a b (fun _ => mask B Y U) (fun _ => 1) n).re := by
  simp only [entry,one_mul]
  let v (j) := positivePart (mask B Y U) (lin (a j) (b j) n)
  change 0 ≤ (∏ j, v j).re
  by_cases h : ∃ j, v j = 0
  · obtain ⟨j,hj⟩ := h
    rw [prod_eq_zero (mem_univ j) hj]
    simp
  · have he : ∀ j, v j = 1 := by
      intro j
      have hn : v j ≠ 0 := fun he => h ⟨j,he⟩
      unfold v positivePart at *
      split_ifs at hn ⊢ with hh
      · exact (hn rfl).elim
      · exact (mask_binary B Y U _).resolve_left hn
    simp [he]

theorem large_on_progression (hm : 0 < m) (hd : ∀ j, 0 < lin (a j) (b j) m)
    (hB : ∀ j, (lin (a j) (b j) m:ℝ) ≤ B) (hy : 0 ≤ Y) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop,
      η*X < ‖partialSum (entry a b (fun _ => mask B Y (X^2)) (fun _ => 1)) ⌊X⌋₊‖ := by
  let Q := ∏ p ∈ primes Y, p
  have hq : ∀ p ∈ primes Y, p ∣ Q := fun p hp => dvd_prod_of_mem _ hp
  have hQ : 0 < Q := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  refine ⟨1/(8*Q:ℝ),by positivity,?_⟩
  filter_upwards [many hm hQ, square_bound a (fun j => lin (a j) (b j) m),
    eventually_gt_atTop 0] with X hs hx hx'
  obtain ⟨s,hs,hs',hc⟩ := hs
  have hX : (⌊X⌋₊:ℝ) ≤ X := Nat.floor_le hx'.le
  let w := entry a b (fun _ => mask B Y (X^2)) (fun _ => 1)
  have he (n) (hn : n ∈ s) : w n = 1 := by
    obtain ⟨r,rfl⟩ := hs' n hn
    have hle : ((Q*r:ℕ):ℝ) ≤ X := (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans
      (mem_Icc.mp (hs hn)).2)).trans hX
    simp only [w,entry,one_mul]
    refine prod_eq_one fun j _ => ?_
    rw [translate (hd j),positivePart,ite_eq_right (by have h := hd j; omega)]
    exact survives hy (hd j) (hB j) hq _ r (by simpa using hx j (Q*r) hle)
  calc
    _ < (1/(4*Q:ℝ))*X := by gcongr; norm_num
    _ ≤ (s.card:ℝ) := hc
    _ = ∑ n ∈ s, (w n).re := by
      rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun n hn => by simp [he n hn])]
      simp
    _ ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (w n).re :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => entry_nonneg a b B Y (X^2) _
    _ ≤ _ := by rw [←Complex.re_sum]; exact Complex.re_le_norm _

/-- Neither the forms nor the threshold have to move. The same completely
multiplicative {0,1}-valued function is used at every site, with weight one,
and defeats all tested characters and real frequencies simultaneously. -/
theorem obstruction (a : Fin k → ℕ) (b : Fin k → ℤ) (ha : ∀ j, 0 < a j) (C : ℝ) :
    ∃ η Y : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop, ∃ f : ℕ → ℂ,
      MultiplicativeDisk f ∧ (∀ n, f n = 0 ∨ f n = 1) ∧ (∀ m n, f (m*n) = f m * f n) ∧
      η*X < ‖partialSum (entry a b (fun _ => f) (fun _ => 1)) ⌊X⌋₊‖ ∧
      ∀ Z : ℝ, Y ≤ Z → ∀ q : ℕ, ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        C + penalty X Z ≤ distSq f (twist χ t) Z := by
  obtain ⟨m,hm,hd⟩ := positive_start ha b
  let B := ∑ j, (lin (a j) (b j) m:ℝ)
  have hb : 0 ≤ B := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hB (j) : (lin (a j) (b j) m:ℝ) ≤ B :=
    single_le_sum (f := fun i => (lin (a i) (b i) m:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ j)
  obtain ⟨Y,hy,hl⟩ := mask_lower hb C
  obtain ⟨η,hη,hp⟩ := large_on_progression hm hd hB (hb.trans hy)
  refine ⟨η,Y,hη,?_⟩
  filter_upwards [hl,hp] with X hl' hp'
  exact ⟨_,mask_disk B Y (X^2),mask_binary B Y (X^2),mask_mul B Y (X^2),hp',hl'⟩

end
end AffineElliott.Frequency
end
