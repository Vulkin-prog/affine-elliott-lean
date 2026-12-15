module

public import AffineElliott.EvenOrbits

/-! # The interval inverse theorem with a finite set of tests at primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace FH
open Chowla.Terminal

variable {u : ℕ → ℕ → ℂ} {l m : ℕ → ℕ} {C δ : ℝ}

/-- Cancellation at each individual modulus forces cancellation in every
fixed positive order. The left endpoints may approach the origin. -/
theorem Quiet.gowers (hc : Quiet u l m) (hl : ∀ i, 0 < l i) (hu : AlongPrimes u)
    (hm : Tendsto m atTop atTop) (hC : ∀ᶠ i in atTop, ((l i:ℝ)+m i) ≤ C*m i)
    (d : ℕ) (hδ : 0 < δ) : ∀ᶠ i in atTop, blockGowers (d+1) (u i) (l i) (m i) < δ := by
  let R := blockDensity d * δ^(2^(d+1))
  have hR : 0 < R := mul_pos (blockDensity_pos _) (by positivity)
  let b := min 1 (R/2)
  have hb : 0 < b := by unfold b;positivity
  have hb' : b^(2^(d+1)) < R :=
    (pow_le_of_le_one hb.le (min_le_left ..) (by positivity)).trans_lt
      ((min_le_right ..).trans_lt (by linarith))
  filter_upwards [hc.upper hl hu hm hC (Nat.succ_pos d) hb,
    hm.eventually (eventually_gt_atTop 0)] with i hi hmi
  by_contra! he
  exact hb'.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le he _)
    (blockDensity_pos d).le).trans ((block_raise d _ _ hmi).trans
      (pow_le_pow_left₀ (blockGowers_nonneg (d+1) _ _ _) hi _)))

/-- One integer bounds the length threshold, primes to test, output
modulus and reciprocal of the resulting density. -/
theorem finite {a : ℕ} (ha : 0 < a) (M d : ℕ) (C : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ l m : ℕ, 0 < l → Q ≤ m → (l:ℝ)+m ≤ C*m →
    ∀ f : ℕ → ℂ, (∀ n, 0 < n → ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → (p:ZMod a) = 1 → M < p → p ≤ Q → PrimeRule f p) →
      δ ≤ blockGowers (d+1) f l m →
      ∃ q, 0 < q ∧ q ≤ Q ∧ ¬ quiet f l m q ((Q:ℝ)⁻¹*m) := by
  by_contra! hn
  choose l m hl hm hC f hf hp he hq using fun i => hn (i+1) (Nat.succ_pos i)
  have hg : Tendsto m atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => le_trans (Nat.le_succ i) (hm i)) tendsto_id
  have hc : Quiet f l m := by
    intro q hq' ε hε
    filter_upwards [eventually_ge_atTop q,tendsto_natCast_atTop_atTop.eventually_ge_atTop ε⁻¹]
      with i hi hi' a b ha hb hb' t ht
    have hi'' : ((↑(i+1:ℕ)):ℝ)⁻¹ ≤ ε := by
      rw [inv_le_iff_one_le_mul₀ (by positivity),mul_comm]
      exact (inv_le_iff_one_le_mul₀ hε).mp (hi'.trans (Nat.cast_le.mpr (Nat.le_succ i)))
    exact (hq i q hq' (hi.trans (Nat.le_succ i)) a b ha hb hb' t ht).trans
      (mul_le_mul_of_nonneg_right hi'' (Nat.cast_nonneg _))
  have hu : AlongPrimes f := by
    refine ⟨hf,a,M,ha,fun p hpp he' hM => ?_⟩
    filter_upwards [eventually_ge_atTop p] with i hi
    exact hp i p hpp he' hM (hi.trans (Nat.le_succ i))
  obtain ⟨i,hi⟩ := (hc.gowers hl hu hg (Eventually.of_forall hC) d hδ).exists
  exact hi.not_ge (he i)

end FH

/-- A subinterval and a single class carrying a large unweighted sum. -/
def LargeClass (f : ℕ → ℂ) (l m Q : ℕ) (b : ℝ) :=
  ∃ q, 0 < q ∧ q ≤ Q ∧ ∃ a v, l ≤ a ∧ a ≤ v ∧ v ≤ l+m ∧ ∃ t < q,
    b < ‖∑ n ∈ Ico a v with n % q = t, f n‖

variable {u : ℕ → ℕ → ℂ} {X : ℕ → ℝ} {c C δ : ℝ}

theorem FixedPrimeRule.along (h : FixedPrimeRule u) : FH.AlongPrimes u :=
  ⟨h.1,1,2,one_pos,fun p hp _ _ => h.2 p hp⟩

/-- Lemma 8.3 on all intervals of comparable length simultaneously.
One fixed progression of primes suffices. -/
theorem fh_disk (hX : Tendsto X atTop atTop) (hu : FH.AlongPrimes u)
    (hc : 0 < c) (hC : 0 ≤ C) (d : ℕ) (hδ : 0 < δ) :
    ∃ Q : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, ∀ l m : ℕ, 0 < l →
      (l:ℝ)+m ≤ C*X i → c*X i ≤ m → δ ≤ blockGowers (d+1) (u i) l m →
        LargeClass (u i) l m Q (ε*X i) := by
  obtain ⟨hb,a,M,ha,hp⟩ := hu
  obtain ⟨Q,hQ,hf⟩ := FH.finite ha M d (C/c) hδ
  have h₁ : ∀ᶠ i in atTop, ∀ p ∈ Ioc M Q, p.Prime → (p:ZMod a) = 1 → PrimeRule (u i) p := by
    refine (eventually_all_finset _).mpr fun p h => ?_
    by_cases h' : p.Prime ∧ (p:ZMod a) = 1
    · exact (hp p h'.1 h'.2 (mem_Ioc.mp h).1).mono (fun _ h'' _ _ => h'')
    exact Eventually.of_forall (fun _ h₁ h₂ => (h' ⟨h₁,h₂⟩).elim)
  refine ⟨Q,(Q:ℝ)⁻¹*c,by positivity,?_⟩
  filter_upwards [h₁,hX.eventually_ge_atTop (Q/c)] with i hi hxi l m hl ht hm he
  have hq : Q ≤ m :=
    Nat.cast_le.mp (((div_le_iff₀' hc).mp hxi).trans hm)
  have h' : (l:ℝ)+m ≤ C/c*m := ht.trans (by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm (X i)]
    exact mul_le_mul_of_nonneg_left hm hC)
  obtain ⟨q,hp',hq',hn⟩ := hf l m hl hq h' (u i) (hb i)
    (fun p hp h hM hQ => hi p (mem_Ioc.mpr ⟨hM,hQ⟩) hp h) he
  unfold FH.quiet at hn
  push Not at hn
  obtain ⟨a,v,ha,hv,hv',t,ht,hn⟩ := hn
  exact ⟨q,hp',hq',a,v,ha,hv,hv',t,ht,lt_of_le_of_lt
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hm (by positivity)) hn⟩

end
end AffineElliott
end
