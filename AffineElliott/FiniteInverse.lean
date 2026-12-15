module

public import AffineElliott.FiniteSplit

/-! # Arithmetic consequences of a large finite-prime mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M B Q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {s : Fin k → PhaseSite} {c : Fin k → Candidate} {w : ℕ → ℂ} {z δ : ℝ}

theorem omitted_cost {S : Finset ℕ} (hQ : 0 < Q) (hs : ∀ p ∈ S, p ∣ Q)
    {f : ℕ → ℝ} (he : ∀ p ∈ S, f p ≤ 2) : ∑ p ∈ S, f p ≤ 2*(Q:ℝ) := by
  have h : S ⊆ Ioc 0 Q := by
    intro p hp
    exact mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos (hs p hp) hQ,Nat.le_of_dvd hQ (hs p hp)⟩
  have hc : S.card ≤ Q := by simpa using card_le_card h
  exact (sum_le_card_nsmul _ _ _ he).trans (by
    rw [nsmul_eq_mul,mul_comm]; gcongr)

theorem fill_omitted {f : ℕ → ℂ} (hf : Phase f) (hQ : 0 < Q) (z : ℝ) :
    distSq f (fun _ => 1) z ≤
      (∑ p ∈ otherPrimes z Q, (1-(f p).re)/p) + 2*(Q:ℝ) := by
  have he := sum_sdiff_eq_sub (f:=fun p => (1-(f p).re)/p)
    (show otherPrimes z Q ⊆ primes z from filter_subset _ _)
  simp only [distSq,map_one,mul_one]
  rw [add_comm,← sub_le_iff_le_add,← he]
  refine omitted_cost hQ ?_ ?_
  · intro p hp
    obtain ⟨e,h⟩ := mem_sdiff.mp hp
    exact by_contra fun k => h (mem_filter.mpr ⟨e,k⟩)
  · intro p hp
    have pr := (mem_filter.mp (mem_sdiff.mp hp).1).2
    have h : |(f p).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (hf.2 p pr.pos)
    rw [div_le_iff₀ (Nat.cast_pos.mpr pr.pos)]
    linarith [(abs_le.mp h).1,show (1:ℝ) ≤ p by exact_mod_cast pr.one_le]

theorem block_level_bound (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (hB : 0 < B) (hd : M ∣ B) :
    ∃ C : ℕ, ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ),
      Weight M w → ∀ z : ℝ, 0 ≤ z → δ ≤ ‖arithmeticMean a b M s c w z‖ →
      blockLevel B c ≤ C := by
  obtain ⟨T,hT⟩ := conductor_bound hGRH ha hM hδ (k+1)
  let L := max B T
  refine ⟨B*L^k,?_⟩
  intro s c w hw z hz hl
  have hq (i : Fin k) : (c i).q ≤ L := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => (c j).q) ⟨i,mem_univ i⟩
    have he (l) := hj l (mem_univ l)
    apply (he i).trans
    rcases le_total (c j).q B with h|h
    · exact h.trans (le_max_left _ _)
    have hQ := blockLevel_pos hB c
    have hMQ : M ∣ blockLevel B c := hd.trans (dvd_mul_right _ _)
    have h₁ := (factors_large ha hM hw hz hQ hMQ (candidate_dvd _ _) hl).1
    apply le_trans _ (le_max_right _ _)
    exact hT _ _ (c j).pos (Nat.le_of_dvd hQ (candidate_dvd B c j)) (level_upper h he)
      w hw _ (fun l => (c l).base_based (s l) z (candidate_dvd B c l))
      (c j).χ (c j).primitive j ((c j).base_away _ _ _) h₁
  apply Nat.mul_le_mul_left
  have e : (∏ j, (c j).q) ≤ ∏ _j : Fin k, L :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => hq j)
  simpa using e

/-- The first arithmetic conclusions of Section 5. No hypothesis on the
sizes of the heights or on a fit is needed for this implication. -/
theorem finite_inverse (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : Fin k → PhaseSite) (c : Fin k → Candidate) (w : ℕ → ℂ),
      Weight M w → ∀ z : ℝ, 0 ≤ z → δ ≤ ‖arithmeticMean a b M s c w z‖ →
      ∀ j, ((c j).q:ℝ) ≤ C ∧ distSq ((c j).errorPhase (s j)) (fun _ => 1) z ≤ C := by
  obtain ⟨B,hB,hM',h⟩ := roots_outside ha hM
  obtain ⟨C,hC⟩ := block_level_bound hGRH ha hM hδ hB hM'
  let U := lossConstant a b - log δ + 2*C
  refine ⟨max (max 1 (C:ℝ)) U,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro s c w hw z hz hl j
  let Q := blockLevel B c
  have hQ := blockLevel_pos hB c
  have hq := hC s c w hw z hz hl
  have he : M ∣ Q := hM'.trans (dvd_mul_right _ _)
  have hp := (factors_large ha hM hw hz hQ he (candidate_dvd _ _) hl).2
  have hs (p : ℕ) (hp : p ∈ otherPrimes z Q) : p.Prime ∧ SimpleRoots a b p :=
    ⟨other_prime hp,h p (other_prime hp)
      (fun e => (mem_filter.mp hp).2 (dvd_mul_of_dvd_left e _))⟩
  have hh := good_distance ha hδ hs (Z:=fun i => (c i).errorPhase (s i))
    (fun i p hp => ((c i).error_phase (s i)).2 p (other_prime hp).pos) hp j
  refine ⟨le_trans (Nat.cast_le.mpr ((Nat.le_of_dvd hQ (candidate_dvd _ _ j)).trans hq))
    ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  apply le_trans _ (le_max_right _ _)
  exact (fill_omitted ((c j).error_phase (s j)) hQ z).trans
    (add_le_add hh (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by norm_num)))

end
end AffineElliott
end
