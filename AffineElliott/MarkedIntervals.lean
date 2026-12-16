module

public import AffineElliott.Splice
public import AffineElliott.Dyadic
public import AffineElliott.Cutoff

/-! # Simultaneous inversion on bounded multiples of the scale

The original cutoffs and the moment normalization refer to X throughout.
The auxiliary dyadic interval is selected without changing the summand.
-/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X Y α δ : ℝ}

def GeneralSite.trim (s : GeneralSite) (Y : ℝ) : GeneralSite :=
  ⟨min s.cutoff Y,s.f,s.value,s.mult,fun n _ => s.bound n⟩

theorem GeneralSite.trim_value (s : GeneralSite) (Y : ℝ) : (s.trim Y).value = s.value := by
  funext n
  by_cases hn : n = 0
  · simp [GeneralSite.value,marked,positivePart,hn]
  have hn' := Nat.pos_of_ne_zero hn
  let z := min s.cutoff Y
  have hz : z ≤ s.cutoff := min_le_left _ _
  have hd := parts_pos z hn'
  have he : smooth s.cutoff n = smooth z n * smooth s.cutoff (rough z n) := by
    simpa only [splice,parts_mul _ hn'] using smooth_splice hz hn' hn'
  have hc := (parts_coprime z n).of_dvd_right (smooth_dvd hd.2 s.cutoff)
  change marked z s.f (marked s.cutoff s.f s.B) n = marked s.cutoff s.f s.B n
  simp only [marked,positivePart,ite_eq_right hn,ite_eq_right hd.2.ne']
  rw [rough_nested hz hn',he,s.mult.2.2 _ _ hd.1 (parts_pos _ hd.2).1 hc,mul_assoc]

theorem trim_range (hα : 0 < α) (hu : α ≤ 1) (hX : 2 ≤ log X)
    (hy' : 0 < Y) (hY : 1 ≤ log Y) (hy : Y ≤ X^2) {s : GeneralSite} (hs : s.admissible X α) :
    (s.trim Y).admissible Y (α/2) := by
  refine ⟨le_min (le_trans ?_ hs.1) ?_,min_le_right _ _⟩
  · apply exp_le_exp.mpr
    have he : log Y ≤ (log X)^2 := by
      have h := Real.log_le_log hy' hy
      rw [Real.log_pow] at h
      norm_num at h
      nlinarith
    refine (rpow_le_rpow (by linarith : 0 ≤ log Y) he (by positivity : 0 ≤ α/2)).trans_eq ?_
    rw [← rpow_natCast_mul (by linarith : 0 ≤ log X)]
    norm_num
    ring_nf
  apply le_trans _ (exp_log hy').le
  exact exp_le_exp.mpr ((rpow_le_rpow_of_exponent_le hY
    (by linarith : α/2 ≤ 1)).trans_eq (rpow_one _))

theorem trim_close {s : GeneralSite} {t K : ℝ} (hy : 1 < Y) (h : s.cutoff ≤ Y^2)
    (hc : Close s.f (min s.cutoff Y) K t) : Close s.f s.cutoff (K+4*(2:ℕ)) t := by
  rcases le_total s.cutoff Y with h'|h'
  · rw [min_eq_left h'] at hc
    obtain ⟨q,hq,hq',χ,hχ,hd⟩ := hc
    exact ⟨q,hq,by linarith,χ,hχ,by linarith⟩
  rw [min_eq_right h'] at hc
  exact close_move s.mult hy h hc


/-- Restrict to the input interval before extracting a dyadic subinterval.
This avoids any requirement on its lower endpoint other than positivity. -/
theorem extract_interval {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    {I : Finset ℕ} (ho : Set.OrdConnected (I : Set ℕ)) {N : ℕ} (hi : I ⊆ Icc 1 N)
    {η : ℝ} (hη : 0 < η) (hs : η*N < ‖∑ n ∈ I, g n‖) :
    ∃ Y : ℝ, η/4*N < Y ∧ Y ≤ N ∧
      ∃ J : Finset ℕ, InScale Y J ∧ J ⊆ I ∧ η/2 * Y < ‖∑ n ∈ J, g n‖ := by
  let f := fun n => if n ∈ I then g n else 0
  have he (A : Finset ℕ) : ∑ n ∈ A, f n = ∑ n ∈ A ∩ I, g n := by
    have h : A ∩ I = A.filter (· ∈ I) := by ext; simp
    rw [h,sum_filter]
  have h1 : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    unfold f
    split
    · exact hg n
    · simp
  have hp : η*N < ‖partialSum f N‖ := by
    rw [partialSum,he,inter_eq_right.mpr hi]
    exact hs
  obtain ⟨Y,hlo,hhi,J,⟨hc,hJ⟩,hl⟩ := extract_scale h1 hη hp
  rw [he] at hl
  refine ⟨Y,hlo,hhi,J ∩ I,⟨?_,fun n hn => hJ n (mem_inter.mp hn).1⟩,
    inter_subset_right,hl⟩
  rw [coe_inter]
  exact hc.inter ho

/-- The convention at the end of Section 1 for the marked inverse theorem.
The interval can start anywhere among positive integers. A single K works
for all such intervals, all the original cutoffs and all the marked rows.
Only the dyadic assertion with exponent α/2 is used. -/
theorem interval_inverse (hα : 0 < α) (hu : α ≤ 1)
    (hi : InverseAt a b M (α/2)) {C : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ I : Finset ℕ, Set.OrdConnected (I : Set ℕ) →
        (∀ n ∈ I, 0 < n ∧ (n:ℝ) ≤ C*X) →
      ∀ f B : Fin k → ℕ → ℂ, (∀ j, MultiplicativeDisk (f j)) →
        (∀ j n, 0<n → ‖B j n‖ ≤ 1) → ∀ w : ℕ → ℂ, Weight M w →
      ∀ y : Fin k → ℝ, (∀ j, exp ((log X)^α) ≤ y j ∧ y j ≤ X) →
      δ * X ≤ ‖markedSum a b f B y w I‖ →
      Simultaneous (beta a b) f y X K := by
  let D := C+1
  have hd : 2 ≤ D := by unfold D; linarith
  have hd' : 0 < D := by linarith
  let η := δ/2/D
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,ht⟩ := hi (η/2) (half_pos hη)
  have hk : 0 ≤ K := by linarith
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 (ht.and (tendsto_log_atTop.eventually_ge_atTop 1))
  have htN : Tendsto (fun X : ℝ => ⌊D*X⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hd')
  refine ⟨max (K+8) (K*D^k),le_trans (by linarith : 1 ≤ K+8) (le_max_left _ _),?_⟩
  filter_upwards [htN.eventually (scale_floor hη),eventually_ge_atTop (Y₀^2),
    eventually_ge_atTop D, tendsto_log_atTop.eventually_ge_atTop 2]
    with X hfloor hx₀ hx hlog I ho hi' f B hf hB w hw y hy hs
  have hx' : 0 < X := hd'.trans_le hx
  let N := ⌊D*X⌋₊
  have hN : (N:ℝ) ≤ D*X := Nat.floor_le (by positivity)
  have hxN : X ≤ (N:ℝ) := by
    have h : D*X < (N:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith [mul_le_mul_of_nonneg_right hd hx'.le]
  let s := fun j => (⟨y j,f j,B j,hf j,hB j⟩ : GeneralSite)
  let g := fun n => w n * ∏ j, (s j).value (lin (a j) (b j) n)
  have hg (n) : ‖g n‖ ≤ 1 := by
    unfold g
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans ?_
    exact (Finset.norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => (s j).bound _))
  have hI : I ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hp,hr⟩ := hi' n hn
    exact mem_Icc.mpr ⟨hp,Nat.le_floor (hr.trans (mul_le_mul_of_nonneg_right
      (show C ≤ D by unfold D; linarith) hx'.le))⟩
  have hbig : η*N < ‖∑ n ∈ I, g n‖ := by
    refine lt_of_lt_of_le ?_ hs
    calc η*N ≤ η*(D*X) := mul_le_mul_of_nonneg_left hN hη.le
      _ = δ*X/2 := by unfold η; field_simp
      _ < δ*X := half_lt_self (by positivity)
  obtain ⟨Y,hlo,hhi,J,hJ,-,hl⟩ := extract_interval hg ho hI hη hbig
  obtain ⟨hy₁,hy₂⟩ := hfloor Y hlo
  have hy' : 0 < Y := by linarith
  obtain ⟨hinv,hlY⟩ := hY₀ Y (by nlinarith)
  let r := fun j => (s j).trim Y
  have hr (j) : (r j).admissible Y (α/2) := by
    refine trim_range hα hu hlog hy' hlY ?_ (hy j)
    exact (hhi.trans hN).trans (by nlinarith)
  have hlarge : η/2 * Y ≤ ‖markedSum a b (fun j => (r j).f) (fun j => (r j).B)
      (fun j => (r j).cutoff) w J‖ := by
    change η/2 * Y ≤ ‖∑ n ∈ J, w n * ∏ j, (r j).value (lin (a j) (b j) n)‖
    simp only [r,GeneralSite.trim_value]
    exact hl.le
  obtain ⟨t,hmom,hclose⟩ := hinv J hJ (fun j => (r j).f) (fun j => (r j).B)
    (fun j => (r j).mult) (fun j => (r j).bounded) w hw (fun j => (r j).cutoff) hr hlarge
  refine ⟨t,fun l => (hmom l).trans ?_,fun j => ?_⟩
  · calc K * Y^l.val ≤ K * (D*X)^l.val :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy'.le (hhi.trans hN) _) hk
         _ = K * D^l.val * X^l.val := by rw [mul_pow,mul_assoc]
         _ ≤ max (K+8) (K*D^k) * X^l.val := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ D)
             l.isLt.le) hk).trans (le_max_right _ _)
  · have hc : Close (f j) (y j) (K+4*(2:ℕ)) (t j) :=
      trim_close (s:=s j) hy₁ ((hy j).2.trans (hxN.trans hy₂)) (hclose j)
    obtain ⟨q,hq,hq',χ,hχ,hχ'⟩ := hc
    norm_num at hq' hχ'
    exact ⟨q,hq,hq'.trans (le_max_left _ _),χ,hχ,hχ'.trans (le_max_left _ _)⟩

end
end AffineElliott
end
