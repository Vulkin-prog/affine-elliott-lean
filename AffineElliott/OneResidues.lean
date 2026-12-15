module

public import AffineElliott.OneChoice
public import AffineElliott.LargeRealization

/-! # Uniform residue-class estimates at one unrestricted site -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s : GeneralSite} {c : Candidate} {o : Option Candidate} {X K A B y ε δ : ℝ}
  {q W N T : ℕ}

theorem slow_split_le (h : 1 ≤ log y) (hy : 0 < y) : slowSplit y ≤ y := by
  rw [slowSplit,splitScale,← le_log_iff_exp_le hy]
  exact (rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (rpow_one _)

theorem floor_room (hT : 2 ≤ T) (hx : 1 ≤ X) :
    X ≤ ((T*⌊X⌋₊:ℕ):ℝ) ∧ ((T*⌊X⌋₊:ℕ):ℝ) ≤ T*X := by
  rw [Nat.cast_mul]
  have hl : (1:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  constructor
  · have hT' : (2:ℝ) ≤ T := by exact_mod_cast hT
    nlinarith [Nat.lt_floor_add_one X]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hx)) (Nat.cast_nonneg _)

theorem residue_norm_total {g : ℕ → ℂ} (h : ¬ residueBound g q N ε) :
    ε < ∑ n ∈ Ioc 0 N, ‖g n‖ := by
  by_contra! he
  apply h
  intro m hm a _
  exact (norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans (Ioc_subset_Ioc le_rfl hm)) (fun _ _ _ => norm_nonneg _)).trans he)

/-- The same exclusion radius works for all real endpoints above the
cutoff, even when their ratio to the cutoff is unbounded. -/
theorem general_residues (K : ℝ) (hq : 0 < q) (hT : 2 ≤ T) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (X : ℝ) (s : GeneralSite) (o : Option Candidate),
      A ≤ s.cutoff → s.cutoff ≤ X → SingleChoice s.f s.cutoff A K o →
      residueBound (s.testOne X o) q (T * ⌊X⌋₊) (δ*X) := by
  have hT' : 0 < T := by omega
  have ht : (0:ℝ) < T := by exact_mod_cast hT'
  obtain ⟨W,hW,he,hb⟩ := choose_cap 1 T hT' (by norm_num : (0:ℝ) < 6) (half_pos hδ)
  obtain ⟨D,_,hd⟩ := deficit_prefix (by positivity) hW he
  let P := q*smallPeriod W
  have hp : 0 < P := Nat.mul_pos hq (smallPeriod_pos _)
  let ε := δ/(4*P)
  have hε : 0 < ε := by unfold ε;positivity
  obtain ⟨L,_,hl⟩ := phase_residues (max K (2*K+lowLoss W)) hp T hε
  obtain ⟨A,ha⟩ := eventually_atTop.mp (((hd.and (eventually_ge_atTop L)).and
    (slowSplit_grows.eventually_ge_atTop W)).and
    ((tendsto_log_atTop.eventually_ge_atTop 1).and (eventually_ge_atTop (1:ℝ))))
  let B := max (max A 1) (2*(2*D+lowLoss W)+2*L)
  have ha' : A ≤ B := (le_max_left ..).trans (le_max_left ..)
  refine ⟨B,(le_max_right ..).trans (le_max_left ..),?_⟩
  intro X s o hy hX h
  obtain ⟨⟨⟨_,hL⟩,hw⟩,hh,hs⟩ := ha s.cutoff (ha'.trans hy)
  have hx := hs.trans hX
  have hx' := zero_lt_one.trans_le hx
  have hz := slow_split_le hh (zero_lt_one.trans_le hs)
  let N := T*⌊X⌋₊
  have hN := floor_room hT hx
  by_contra hn
  have hh' : o = none → deficit s.f s.cutoff ≤ D := by
    rintro rfl
    apply (ha X (ha'.trans (hy.trans hX))).1.1.1 N hN.1 s.cutoff (hw.trans hz) hX _ _
      s.mult s.bounded
    have h' := residue_norm_total hn
    refine le_trans ?_ h'.le
    refine (mul_le_mul_of_nonneg_left hN.2 (by positivity : 0 ≤ δ/2/T)).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ ht.ne']
    exact mul_le_mul_of_nonneg_right (by linarith) hx'.le
  have hk : L ≤ B := (ha B ha').1.1.2
  have hu (σ : PrimeSigns X) := hl X (s.realize W σ) o hL hX
    (h.realize hX hk (le_max_right ..) hh' σ)
  have hg := cap_residue (W:=W) s.mult hq hu
  have h₁ := s.testOne_total hx' hz hX hW hw N o
  have h₂ := hb X hx'.le N hN.2
  rw [Nat.cast_one,one_mul] at h₂
  have eq : δ/2*X + (P:ℝ)*(2*(ε*X)) = δ*X := by unfold ε;field_simp;ring
  apply hn
  rw [← eq]
  exact residue_transfer hg (h₁.trans h₂)

theorem SingleChoice.weaken {f : ℕ → ℂ} (h : SingleChoice f y A K o) (he : B ≤ A) :
    SingleChoice f y B K o := by
  cases o with
  | none => exact fun _ hc => h _ (hc.mono he)
  | some _ => exact h

theorem general_quiet (K : ℝ) {Q : ℕ} (hT : 2 ≤ T) (hδ : 0 < δ) :
    ∀ᶠ A : ℝ in atTop, ∀ (X : ℝ) (s : GeneralSite) (o : Option Candidate),
    A ≤ s.cutoff → s.cutoff ≤ X → SingleChoice s.f s.cutoff A K o →
    ∀ l m : ℕ, 0 < l → l+m ≤ T*⌊X⌋₊ → ∀ q ∈ Ioc 0 Q,
      FH.quiet (s.testOne X o) l m q (δ*X) := by
  have h : ∀ᶠ A : ℝ in atTop, ∀ q ∈ Ioc 0 Q, ∀ (X : ℝ) (s : GeneralSite) (o : Option Candidate),
      A ≤ s.cutoff → s.cutoff ≤ X → SingleChoice s.f s.cutoff A K o →
      residueBound (s.testOne X o) q (T*⌊X⌋₊) (δ/2*X) := by
    refine (eventually_all_finset _).mpr fun q hq => ?_
    obtain ⟨B,_,hB⟩ := general_residues K (mem_Ioc.mp hq).1 hT (half_pos hδ)
    filter_upwards [eventually_ge_atTop B] with A ha X s o hy hX hc
    exact hB X s o (ha.trans hy) hX (hc.weaken ha)
  filter_upwards [h] with A ha X s o hy hX hc l m hl hm q hq a v ha' hv hv' t ht
  have h' := residue_subinterval (ha q hq X s o hy hX hc) (l:=a-1) (r:=v-1)
    (by omega) (by omega) ht
  rw [show Ioc (a-1) (v-1) = Ico a v by ext; simp only [mem_Ioc,mem_Ico];omega] at h'
  exact h'.trans_eq (by ring)

theorem large_prefix (C : ℝ) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ X : ℝ, 1 ≤ X → C*X ≤ ((T*⌊X⌋₊:ℕ):ℝ) := by
  obtain ⟨T,h⟩ := exists_nat_gt (max 2 (2*C))
  have hT : 2 ≤ T := by exact_mod_cast (le_max_left _ _).trans h.le
  refine ⟨T,hT,fun X hx => ?_⟩
  have hl := (floor_room (T:=2) le_rfl hx).1
  push_cast at hl ⊢
  by_cases hc : 0 ≤ C
  · exact (mul_le_mul_of_nonneg_left hl hc).trans (by
      rw [← mul_assoc,mul_comm C]
      exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans h.le) (by positivity))
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (by linarith)).trans (by positivity)

end
end AffineElliott
end
