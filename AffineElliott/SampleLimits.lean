module

public import AffineElliott.CubeFactor
public import AffineElliott.PolyCut

/-! # A common diagonal argument for complete residues and interval samples -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- A residue approximation and a long interval sample have the same
limit whenever they admit these intermediate quantities. For a fixed
cap the period may be arbitrarily large. -/
theorem sample_limits {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {u v : ℕ → E} {p : ℕ → ℕ → E}
    (hp : ∀ j, Tendsto (p j) atTop (𝓝 (u j)))
    (he : ∀ {J N : ℕ → ℕ}, Tendsto J atTop atTop → Tendsto N atTop atTop →
      Tendsto (fun i => dist (p (J i) (N i)) (v (N i))) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 (limUnder atTop u)) ∧ Tendsto v atTop (𝓝 (limUnder atTop u)) := by
  have h (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist (u j) (v n) < ε := by
    have hu : ∃ K, ∀ j ≥ K, ∀ n ≥ K, dist (p j n) (v n) < ε/2 := by
      by_contra! hh
      choose J hJ N hN hd using hh
      have ha := he (tendsto_atTop_mono hJ tendsto_id) (tendsto_atTop_mono hN tendsto_id)
      obtain ⟨i,hi⟩ := (ha.eventually (gt_mem_nhds (half_pos hε))).exists
      exact hi.not_ge (hd i)
    obtain ⟨K,hK⟩ := hu
    filter_upwards [eventually_ge_atTop K] with j hj
    filter_upwards [eventually_ge_atTop K,(Metric.tendsto_nhds.mp (hp j)) _ (half_pos hε)] with n hn hd
    exact (dist_triangle _ (p j n) _).trans_lt (by rw [dist_comm (u j)]; linarith [hK j hj n hn])
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K,hK⟩ := eventually_atTop.mp (h _ (half_pos hε))
    refine ⟨K,fun i hi j hj => ?_⟩
    obtain ⟨n,h₁,h₂⟩ := ((hK i hi).and (hK j hj)).exists
    exact (dist_triangle _ (v n) _).trans_lt (by rw [dist_comm (v n)]; linarith)
  have ht := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hu)
  refine ⟨ht,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨j,hj,hj'⟩ := ((h _ (half_pos hε)).and
    (Metric.tendsto_nhds.mp ht _ (half_pos hε))).exists
  filter_upwards [hj] with n hn
  exact (dist_triangle _ (u j) _).trans_lt (by rw [dist_comm (v n)]; linarith)

theorem sample_diagonal {E : Type*} [MetricSpace E]
    {v : ℕ → E} {p : ℕ → ℕ → E} (hp : ∀ᶠ i in atTop, Tendsto (p i) atTop (𝓝 (v i))) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n in atTop, dist (p i n) (v i) ≤ 1/((i:ℝ)+1) :=
  hp.mono fun i hi => (Metric.tendsto_nhds.mp hi _ (by positivity : 0 < 1/((i:ℝ)+1))).mono
    fun _ e => e.le

theorem choose_samples {P : ℕ → ℕ → Prop} (h : ∀ᶠ i in atTop, ∀ᶠ n in atTop, P i n) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ᶠ i in atTop, P i (N i) := by
  have ex (i) : ∃ n, i ≤ n ∧ ((∀ᶠ k in atTop, P i k) → P i n) := by
    by_cases he : ∀ᶠ k in atTop, P i k
    · obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop i).and he).exists
      exact ⟨n,hn,fun _ => hn'⟩
    exact ⟨i,le_rfl,fun e => (he e).elim⟩
  choose N hN hP using ex
  exact ⟨N,tendsto_atTop_mono hN tendsto_id,h.mono fun i hi => hP i hi⟩

theorem sample_error {E : Type*} [NormedAddCommGroup E] {f g : ℕ → E}
    (h : ∀ᶠ i in atTop, dist (f i) (g i) ≤ 1/((i:ℝ)+1)) :
    Tendsto (fun i => f i - g i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((show Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop from
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop).const_div_atTop 1)
  simpa only [dist_eq_norm] using h

theorem blockGowers_change (d : ℕ) (f g : ℕ → ℂ) (a m : ℕ) :
    |blockGowers (d+1) f a m - blockGowers (d+1) g a m| ≤
      blockGowers (d+1) (fun n => f n - g n) a m := by
  have h := blockGowers_add d (fun n => f n - g n) g a m
  have h' := blockGowers_add d (fun n => (-1:ℂ) * (f n - g n)) f a m
  rw [blockGowers_scale,norm_neg,norm_one,one_mul] at h'
  simp only [neg_one_mul,neg_sub,sub_add_cancel] at h h'
  rw [abs_le]
  constructor <;> linarith

theorem power_change {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (D : ℕ) : |x^D - y^D| ≤ D * |x-y| := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    apply (abs_sub_le _ (y^D*x) _).trans
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hx,
      abs_of_nonneg (pow_nonneg hy D)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx').trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hy hy'))

def sampleMoment (s : ℕ) (v : ℕ → ℂ) (n : ℕ) := globalGowers s v (n:ℝ) ^ (2^s)

theorem sample_periodic {q : ℕ} (hq : 0 < q) {U : ℕ → ℂ} (hu : Weight q U) (d : ℕ) :
    Tendsto (sampleMoment (d+1) U) atTop (𝓝 (residueMoment (d+1) q U)) := by
  have h := periodic_grid hq (U:=fun _ => U) (Eventually.of_forall fun _ => hu)
    (dyadSize_top.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) (fun i => ⌈(i:ℝ)⌉₊) d
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp h)

variable {N : ℕ → ℕ} {u v : ℕ → ℕ → ℂ} {d : ℕ}

def sampleSmall (N : ℕ → ℕ) (d : ℕ) (v : ℕ → ℕ → ℂ) :=
  Tendsto (fun i => globalGowers (d+1) (v i) (N i:ℝ)) atTop (𝓝 0)

theorem sample_of_uniform (hn : Tendsto N atTop atTop)
    (hv : ∀ᶠ i in atTop, ∀ n, ‖v i n‖ ≤ 2)
    (h : UniformSmall (fun i => (N i:ℝ)) (fun i => dyadSize (N i)) 0 d v) :
    sampleSmall N d v :=
  h.global (tendsto_natCast_atTop_atTop.comp hn) (Eventually.of_forall fun _ => le_rfl) le_rfl hv

theorem sample_of_mass (hn : Tendsto N atTop atTop)
    (hv : ∀ᶠ i in atTop, ∀ n, ‖v i n‖ ≤ 2)
    (h : negligible (fun i => (N i:ℝ))
      (fun i => ∑ n ∈ closedDyad (N i), ‖v i n‖)) (d : ℕ) : sampleSmall N d v := by
  have hX : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  exact sample_of_uniform hn hv (uniformSmall_of_mass hX (dyadSize_top.comp hX) hv h)

theorem sample_stable
    (hu : ∀ᶠ i in atTop, ∀ n, ‖u i n‖ ≤ 1) (hv : ∀ᶠ i in atTop, ∀ n, ‖v i n‖ ≤ 1)
    (he : sampleSmall N d (fun i n => u i n - v i n)) :
    Tendsto (fun i => sampleMoment (d+1) (u i) (N i) - sampleMoment (d+1) (v i) (N i))
      atTop (𝓝 0) := by
  let D := 2^(d+1)
  have hh : Tendsto (fun i => (D:ℝ) * globalGowers (d+1) (fun n => u i n-v i n) (N i))
      atTop (𝓝 0) := by
    unfold sampleSmall at he
    simpa only [mul_zero] using he.const_mul (D:ℝ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hh
  filter_upwards [hu,hv] with i h h'
  rw [Real.norm_eq_abs]
  exact (power_change (blockGowers_nonneg _ _ _ _)
    (blockGowers_le_one _ _ _ fun n _ => h n) (blockGowers_nonneg _ _ _ _)
    (blockGowers_le_one _ _ _ fun n _ => h' n) D).trans
      (mul_le_mul_of_nonneg_left (blockGowers_change _ _ _ _ _) (Nat.cast_nonneg D))

theorem sample_scale (s : ℕ) (hs : 0 < s) (c : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    sampleMoment s (fun j => c*f j) n = ‖c‖^(2^s) * sampleMoment s f n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [sampleMoment,globalGowers,blockGowers_scale,mul_pow]
  rfl

end
end AffineElliott
end
