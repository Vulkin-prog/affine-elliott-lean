module

public import AffineElliott.LocalCapture
public import AffineElliott.Splice
public import AffineElliott.CriticalBlocks

/-! # Moving the inversion scale without changing the marked function -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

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

/-- The height range only needs to be polynomial in X. This window is
large enough to handle all fixed endpoint multiples and all prefixes. -/
theorem window_capture (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 0 < Y → X ≤ Y^2 → Y ≤ X^2 →
      ∀ I : Finset ℕ, InScale Y I → ∀ s : Fin k → GeneralSite,
      (∀ j, (s j).admissible X α) → ∀ w : ℕ → ℂ, Weight M w →
      δ*Y ≤ ‖∑ n ∈ I, markedRow a b s w n‖ → ∀ j, ∃ c, CoarseFit (s j) c X B := by
  obtain ⟨K,hK,hh⟩ := inverse_at hGRH ha hM (by positivity : 0 < α/2)
    (by linarith) _ hδ
  let D := 2*(k-1)+1
  let B := max (K+8) (D:ℝ)
  have hB : K+8 ≤ B := le_max_left _ _
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hh.and (eventually_gt_atTop 1)).and
    (tendsto_log_atTop.eventually_ge_atTop 1))
  refine ⟨B,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (N^2),eventually_ge_atTop 1,
    eventually_ge_atTop (amplification (beta a b)*K),tendsto_log_atTop.eventually_ge_atTop 2]
    with X hn hx hcost hl Y hy h₁ h₂ I hi s hs w hw hbig j
  obtain ⟨⟨hi',hY⟩,hY'⟩ := hN Y (by nlinarith)
  let r := fun j => (s j).trim Y
  have hr (l) : (r l).admissible Y (α/2) := trim_range hα hu hl hy hY' h₂ (hs l)
  have he : markedRow a b r w = markedRow a b s w := by
    simp only [markedRow,r,GeneralSite.trim_value]
  rw [← he] at hbig
  obtain ⟨t,ht,hd⟩ := hi' I hi (fun l => (r l).f) (fun l => (r l).B)
    (fun l => (r l).mult) (fun l => (r l).bounded) w hw (fun l => (r l).cutoff) hr hbig
  obtain ⟨q,hq,hq',χ,hχ,hd'⟩ := trim_close (s:=s j) hY ((hs j).2.trans h₁) (hd j)
  norm_num at hq' hd'
  refine ⟨⟨q,hq,χ,hχ,t j⟩,hq'.trans hB,?_,hd'.trans hB⟩
  apply (height_bound ha.2.2 hY.le (zero_le_one.trans hK) ht j).trans
  calc
    _ ≤ X * (X^2)^(k-1) := mul_le_mul hcost
      (pow_le_pow_left₀ hy.le h₂ _) (by positivity) (by linarith)
    _ = X^(D:ℝ) := by rw [rpow_natCast,← pow_mul,pow_succ']
    _ ≤ _ := rpow_le_rpow_of_exponent_le hx (le_max_right _ _)

/-- Testing all constants simultaneously is equivalent to divergence
of the infimum of the squared distances in each fixed search box. -/
def CentralStrong (X : ℕ → ℝ) (s : ℕ → GeneralSite) :=
  ∀ C : ℝ, 1 ≤ C → ∀ᶠ i in atTop, ∀ c : Candidate, ¬CoarseFit (s i) c (X i) C

variable {X : ℕ → ℝ} {s : ℕ → GeneralSite}

theorem CentralStrong.choose (h : CentralStrong X s) (e : Bool) :
    CentralStrong X (fun i => (s i).choose e) :=
  fun B hB => (h B hB).mono fun _ hi _ ha => hi _ (CoarseFit.unchoose e ha)

theorem CentralStrong.comp (h : CentralStrong X s) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    CentralStrong (X ∘ r) (s ∘ r) :=
  fun C hC => hr.eventually (h C hC)

theorem CentralStrong.fixed {g : ℕ → ℂ} (hX : Tendsto X atTop atTop)
    (hs : Strong g) (hf : ∀ i, (s i).f = g) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ᶠ i in atTop, (X i)^ρ ≤ (s i).cutoff) :
    CentralStrong X s := by
  intro C hC
  obtain ⟨D,hD⟩ := exists_nat_gt (C/ρ)
  have hD' := (div_lt_iff₀ hρ).mp hD
  have htc := (tendsto_rpow_atTop (show 0 < C by linarith)).comp hX
  filter_upwards [hy,hX.eventually_gt_atTop 1,htc.eventually (strong_uniform hs C (C+4*D))]
    with i hi hx he c hc
  have h₁ := one_lt_rpow hx hρ
  have h₂ : (X i)^C ≤ (s i).cutoff ^ D := by
    refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans h₁.le) hi _)
    rw [← rpow_mul_natCast (by linarith : 0 ≤ X i)]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have ht := raise_cutoff (s i).mult c.χ c.t (h₁.trans_le hi) h₂
  rw [hf i] at ht
  have hd := hc.2.2
  rw [hf i] at hd
  exact (he _ c.pos hc.1 c.χ _ hc.2.1).not_ge (ht.trans (add_le_add_left hd _))

theorem prefix_windows {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, η/4*⌊t*X⌋₊ < Y → Y ≤ ⌊t*X⌋₊ →
      0 < Y ∧ X ≤ Y^2 ∧ Y ≤ X^2 := by
  let c := η/4*(t/2)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (2/t),
    eventually_ge_atTop (1/c^2)] with Z hz hz' hz'' Y h h'
  have hp := ht.trans_le hz
  have hv : 2 ≤ t*Z := (div_le_iff₀ ht).mp hz' |>.trans_eq (mul_comm _ _)
  have hf : t/2*Z ≤ ⌊t*Z⌋₊ := by linarith [Nat.lt_floor_add_one (t*Z)]
  have h₁ : c*Z < Y := by
    unfold c
    rw [mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hf (by positivity)) h
  refine ⟨lt_trans (by positivity) h₁,?_,?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h₁.le 2)
    have he := (div_le_iff₀ (by positivity : 0 < c^2)).mp hz''
    nlinarith [mul_le_mul_of_nonneg_right he hp.le]
  exact (h'.trans (Nat.floor_le (by positivity))).trans
    ((mul_le_mul_of_nonneg_right hz hp.le).trans_eq (sq _).symm)

theorem strong_marked_prefix (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hα : 0 < α) (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    {s : ℕ → Fin k → GeneralSite} (hs : ∀ᶠ i in atTop, ∀ j, (s i j).admissible (X i) α)
    {w : ℕ → ℕ → ℂ} (hw : ∀ i, Weight M (w i))
    {j : Fin k} (h : CentralStrong X (fun i => s i j)) {t : ℝ} (ht : 0 < t) :
    negligible X (fun i => partialSum (markedRow a b (s i) (w i)) ⌊t * X i⌋₊) := by
  intro ε hε
  let η := ε/t
  have hη : 0 < η := div_pos hε ht
  obtain ⟨B,hB,hb⟩ := window_capture hGRH ha hM hα hu (half_pos hη)
  filter_upwards [hs,h B hB,hX.eventually hb,hX.eventually (prefix_windows hη ht),
    hX.eventually_ge_atTop 0] with i hi hc he hp hx
  by_contra! hl
  have h₁ : η * ⌊t * X i⌋₊ ≤ ε * X i :=
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hη.le).trans_eq
      (by unfold η; field_simp)
  obtain ⟨Y,hY,hy,I,hI,hs'⟩ := extract_scale (markedRow_bound (s:=s i) (hw i) a b)
    hη (h₁.trans_lt hl)
  obtain ⟨h₀,h₂,h₃⟩ := hp Y hY hy
  obtain ⟨c,hc'⟩ := he Y h₀ h₂ h₃ I hI _ hi _ (hw i) hs'.le j
  exact hc c hc'

end
end AffineElliott
end
