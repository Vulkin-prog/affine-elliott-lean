module

public import AffineElliott.RationalSampling

/-! # Harmonic cylinder samples from ordinary interval estimates -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open ErdosGRH
open Chowla (Signal)
variable {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ}
  {M k : ℕ} {q : ℚ} {j : Fin k → ℚ} {c : Fin k → Bool}
  {I : ℕ → Finset ℕ} {w : ℕ → ℕ → ℂ} {a b : ℝ}

/-- Sharp summation by parts with control of every partial sum. -/
theorem harmonic_bound {l r : ℕ} {δ : ℝ} {f : ℕ → ℂ} (hl : l ≤ r)
    (h : ∀ u, l ≤ u → u ≤ r → ‖∑ n ∈ Ioc l u, f n‖ ≤ δ) :
    ‖logSum f l r‖ ≤ δ / ((l:ℝ)+1) := by
  let w (n : ℕ) := 1 / ((n:ℝ)+1)
  let S (u : ℕ) := ∑ n ∈ Ioc l u, f n
  have hp (u) : 0 < w u := by unfold w; positivity
  have hi (u) (hu : l ≤ u) (hr : u ≤ r) :
      ‖logSum f l u - S u * w u‖ ≤ δ*(w l-w u) := by
    induction u,hu using Nat.le_induction with
    | base => simp [logSum,S]
    | succ u hu ih =>
      have he : logSum f l (u+1) - S (u+1) * w (u+1) =
          logSum f l u - S u * w u + S (u+1) * ((w u-w (u+1):ℝ):ℂ) := by
        unfold logSum S
        rw [sum_Ioc_succ_top hu,sum_Ioc_succ_top hu,Complex.ofReal_sub]
        simp only [w,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add,
          Complex.ofReal_natCast,Nat.cast_succ]
        ring
      rw [he]
      apply (norm_add_le ..).trans
      have hw : w (u+1) ≤ w u := by
        unfold w
        exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hw)]
      exact (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_right
        (h _ (by omega) hr) (sub_nonneg.mpr hw))).trans_eq (by ring)
  calc
    _ = ‖logSum f l r - S r * w r + S r * w r‖ := by rw [sub_add_cancel]
    _ ≤ δ*(w l-w r) + δ*w r := by
      apply (norm_add_le ..).trans
      refine add_le_add (hi r hl le_rfl) ?_
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp r).le]
      exact mul_le_mul_of_nonneg_right (h _ hl le_rfl) (hp r).le
    _ = _ := by unfold w; ring

theorem uniform_sums {f : ℕ → ℕ → ℂ}
    (h : ∀ I : ℕ → Finset ℕ, (∀ i, InScale (X i) (I i)) →
      negligible X (fun i => ∑ n ∈ I i, f i n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ J, InScale (X i) J → ‖∑ n ∈ J, f i n‖ ≤ ε * X i := by
  have pick (i : ℕ) : ∃ J, InScale (X i) J ∧ (‖∑ n ∈ J, f i n‖ ≤ ε * X i →
      ∀ K, InScale (X i) K → ‖∑ n ∈ K, f i n‖ ≤ ε * X i) := by
    by_cases good : ∀ K, InScale (X i) K → ‖∑ n ∈ K, f i n‖ ≤ ε * X i
    · exact ⟨∅,⟨by rw [coe_empty]; exact Set.ordConnected_empty,by simp⟩,fun _ => good⟩
    push Not at good
    obtain ⟨K,hK,hg⟩ := good
    exact ⟨K,hK,fun he => False.elim (hg.not_ge he)⟩
  choose J hJ hk using pick
  filter_upwards [h J hJ ε hε] with i hi using hk i hi

theorem harmonic_decay {f : ℕ → ℕ → ℂ} (hX : Tendsto X atTop atTop)
    (hf : ∀ I : ℕ → Finset ℕ, (∀ i, InScale (X i) (I i)) →
      negligible X (fun i => ∑ n ∈ I i, f i n))
    {Y : ℕ → ℝ} (hy : ∀ᶠ i in atTop, X i ≤ Y i ∧ Y i ≤ 2*X i) :
    Tendsto (fun i => logSum (f i) ⌊X i⌋₊ ⌊Y i⌋₊) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hX.eventually_gt_atTop 0,hy,uniform_sums hf hε] with i hx hi h
  rw [dist_zero_right]
  refine (harmonic_bound (δ:=ε * X i) (Nat.floor_mono hi.1) ?_).trans_lt ?_
  · intro u _ hu
    apply h
    refine ⟨by rw [coe_Ioc]; exact Set.ordConnected_Ioc,?_⟩
    intro n hn
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hn
    exact ⟨(Nat.lt_of_floor_lt h₀).le, ((Nat.cast_le.mpr (h₁.trans hu)).trans
      (Nat.floor_le (hx.le.trans hi.1))).trans hi.2⟩
  · exact (div_lt_iff₀ (by positivity)).mpr
      (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hε)

theorem short_sample (hGRH : DirichletLNonvanishingRightOfHalf) (hs : ArrayControl X s)
    (hd : ∀ i n, 0 < n → ‖d i n‖ = 1) (hj : ∀ r, j r ≠ q) (c : Fin k → Bool)
    (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    Tendsto (fun i => logSum (entry (s i) (d i) q j c (w i))
      ⌊a*X i⌋₊ ⌊b*X i⌋₊) atTop (𝓝 0) := by
  obtain ⟨C,hC,hY⟩ := Comparable.scale hs.1 ha
  have hy : ArrayLimit (fun i => a*X i) s := arrays_comparable (tendsto_arrays hs) hC hY
  apply harmonic_decay (Y:=fun i => b*X i) hy.large
    (fun I hI => distinguished hGRH hy hd hj c hM hw hI)
  filter_upwards [hs.1.eventually_ge_atTop 0] with i hi
  exact ⟨mul_le_mul_of_nonneg_right hab hi,
    (mul_le_mul_of_nonneg_right hb hi).trans_eq (mul_assoc ..)⟩

/-- On any compact slice, the genuine logarithmic sample has vanishing
mixed moments whenever the distinguished coordinate occurs only once. -/
theorem log_sample (hGRH : DirichletLNonvanishingRightOfHalf) (hs : ArrayControl X s)
    (hd : ∀ i n, 0 < n → ‖d i n‖ = 1) (hj : ∀ r, j r ≠ q) (c : Fin k → Bool)
    (hM : 0 < M) (hw : ∀ i, Weight M (w i)) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun i => logSum (entry (s i) (d i) q j c (w i))
      ⌊a*X i⌋₊ ⌊b*X i⌋₊) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  rw [div_lt_iff₀ ha] at hn
  induction n generalizing b with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith
  | succ n ih =>
    by_cases hb : b ≤ 2*a
    · exact short_sample hGRH hs hd hj c hM hw ha hab hb
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hc : a < b-a := by linarith
    have h₁ := ih hc.le (by linarith)
    have h₂ := short_sample hGRH hs hd hj c hM hw (ha.trans hc)
      (show b-a ≤ b by linarith) (by linarith)
    apply Tendsto.congr' _ (show Tendsto _ _ (𝓝 (0:ℂ)) by simpa only [add_zero] using h₁.add h₂)
    filter_upwards [hs.1.eventually_ge_atTop 0] with i hi
    exact sum_Ioc_consecutive (fun n => entry (s i) (d i) q j c (w i) n/(n:ℂ))
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hc.le hi))
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith : b-a ≤ b) hi))

end LimitLaw

end
end AffineElliott
end
