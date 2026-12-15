module

public import AffineElliott.KataiWeights

/-! # The fixed-prime criterion with a prescribed progression of allowed primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Pair sum with the original cutoffs on both functions. -/
def primePair (N : ℕ) (b : ℕ → ℂ) (p q : ℕ) :=
  ∑ n ∈ Ioc 0 N, b (p*n) * conj (b (q*n))

namespace Katai
variable {A : Finset ℕ} {N p : ℕ} {D b : ℕ → ℂ} {ω : ℕ → ℂ} {δ ε : ℝ}

theorem pair_diagonal (hp : 0 < p) (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (hz : ∀ n, N < n → b n = 0) :
    ‖primePair N b p p‖ ≤ N * (p:ℝ)⁻¹ := by
  have e := dilation_sum (D:=b) (b:=fun n => conj (b n)) hp (N:=N)
    (fun n h => by simp [hz _ h])
  rw [primePair,← e]
  refine (norm_sum_le ..).trans ((sum_le_sum ?_).trans (count_slice N hp))
  intro n hn
  split
  · rw [norm_mul,RCLike.norm_conj]
    exact disk_weight_mul (hb _ (mem_Ioc.mp hn).1) (norm_nonneg _) (hb _ (mem_Ioc.mp hn).1)
  · simp

def amplify (A : Finset ℕ) (ω b : ℕ → ℂ) (u : ℕ) := ∑ p ∈ A, ω p * b (p*u)

theorem gram (hω : ∀ p ∈ A, ‖ω p‖ ≤ 1) :
    (∑ u ∈ Ioc 0 N, ‖amplify A ω b u‖^2) ≤
    ∑ p ∈ A, ∑ q ∈ A, ‖primePair N b p q‖ := by
  have e : ((∑ n ∈ Ioc 0 N, ‖amplify A ω b n‖^2:ℝ):ℂ) =
      ∑ p ∈ A, ∑ q ∈ A, (ω p * conj (ω q)) * primePair N b p q := by
    simp only [amplify,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,
      sum_mul,mul_sum,map_mul,primePair]
    rw [sum_comm (s:=A) (t:=A),sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun n _ => ?_
    ring
  have hr := congrArg Complex.re e
  rw [Complex.ofReal_re] at hr
  rw [hr,Complex.re_sum]
  refine sum_le_sum fun p hp => ?_
  rw [Complex.re_sum]
  refine sum_le_sum fun q hq => (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (disk_weight_mul (hω _ hp)
    (norm_nonneg _) (hω _ hq))

theorem small_pairs (hA : ∀ p ∈ A, p.Prime)
    (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1) (hz : ∀ n, N < n → b n = 0)
    (hε : 0 < ε) (hs : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ‖primePair N b p q‖ ≤ ε * N) :
    (∑ p ∈ A, ∑ q ∈ A, ‖primePair N b p q‖) ≤ (divMass A + (#A:ℝ)^2 * ε)*N := by
  calc
    _ ≤ ∑ p ∈ A, ∑ q ∈ A, ((if q = p then (N:ℝ) * (p:ℝ)⁻¹ else 0) + ε * N) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      by_cases e : p = q
      · subst q
        rw [ite_eq_left rfl]
        exact (pair_diagonal (hA p hp).pos hb hz).trans (le_add_of_nonneg_right (by positivity))
      · simpa [Ne.symm e] using hs _ hp _ hq e
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
      rw [sum_congr (s₂:=A) rfl (g:=fun p : ℕ => N * (p:ℝ)⁻¹) (fun p hp => ite_eq_left hp)]
      rw [← mul_sum,divMass,Chowla.Divisors.mass]
      ring

theorem weighted_cs (hD : ∀ n, 0 < n → ‖D n‖ ≤ 1) (g : ℕ → ℂ) :
    ‖∑ n ∈ Ioc 0 N, D n * g n‖^2 ≤ N * ∑ n ∈ Ioc 0 N, ‖g n‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
  have h : ∑ n ∈ Ioc 0 N, ‖D n * g n‖ ≤ ∑ n ∈ Ioc 0 N, ‖g n‖ := by
    refine sum_le_sum fun n hn => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hD _ (mem_Ioc.mp hn).1)
  apply (pow_le_pow_left₀ (by positivity) h _).trans
  simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq (Ioc 0 N) (fun _ => (1:ℝ))
    (fun n => ‖g n‖)

theorem compare (hA : ∀ p ∈ A, p.Prime) (hD : ∀ n, 0 < n → ‖D n‖ ≤ 1)
    (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1) (hz : ∀ n, N < n → b n = 0)
    (hw : ∀ p ∈ A, ‖ω p‖ ≤ 1)
    (he : ∀ p ∈ A, ∀ n : ℕ, 0 < n → ¬ p ∣ n → D (p*n) = ω p * D n)
    (hp : ∀ p ∈ A, 2 * (p:ℝ)⁻¹ ≤ δ/4) :
    ‖(∑ n ∈ Ioc 0 N, (multiplicityAt A n:ℂ) * (D n * b n)) -
      ∑ n ∈ Ioc 0 N, D n * amplify A ω b n‖ ≤ (δ/4) * N * divMass A := by
  have e : (∑ n ∈ Ioc 0 N, (multiplicityAt A n:ℂ) * (D n * b n)) =
      ∑ p ∈ A, ∑ u ∈ Ioc 0 N, D (p*u) * b (p*u) := by
    simp only [multiplicity_sum,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_one,
      Complex.ofReal_zero,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p h => dilation_sum (D:=D) (hA p h).pos hz
  rw [e]
  simp only [amplify,mul_sum]
  rw [sum_comm (s:=Ioc 0 N),← sum_sub_distrib,divMass,Chowla.Divisors.mass,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun p h => ?_)
  apply (repeated (hA p h).pos hD hb hz (hw p h) (he p h)).trans
  rw [mul_right_comm 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp p h) (by positivity))
    (by positivity)

end Katai

namespace Katai
variable {A : Finset ℕ} {N : ℕ} {D b : ℕ → ℂ} {δ ε : ℝ}

theorem extract (hN : 0 < N) (hδ : 0 < δ) (hε : 0 < ε)
    (hA : ∀ p ∈ A, p.Prime) (hm : 0 < divMass A) (hl : 64 < δ^2 * divMass A)
    (hsize : (#A:ℝ)^2*ε ≤ divMass A)
    (hp : ∀ p ∈ A, 2 * (p:ℝ)⁻¹ ≤ δ/4)
    (hv : ∑ n ∈ Ioc 0 N, (multiplicityAt A n - divMass A)^2 ≤ 2*divMass A*N)
    (hD : ∀ n, 0 < n → ‖D n‖ ≤ 1) (hr : ∀ p ∈ A, PrimeRule D p)
    (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1) (hz : ∀ n, N < n → b n = 0)
    (hc : δ*N ≤ ‖∑ n ∈ Ioc 0 N, D n * b n‖) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ε*N < ‖primePair N b p q‖ := by
  unfold PrimeRule at hr
  choose! ω hw he using hr
  have h1 := insert_weight hD hb hv
  have h2 := compare hA hD hb hz hw he hp
  have hs : √(2*divMass A) ≤ δ/4*divMass A := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [mul_lt_mul_of_pos_right hl hm]⟩
  have hh := norm_sub_le_norm_sub_add_norm_sub
    ((divMass A:ℂ) * ∑ n ∈ Ioc 0 N, D n * b n)
    (∑ n ∈ Ioc 0 N, (multiplicityAt A n:ℂ) * (D n * b n))
    (∑ n ∈ Ioc 0 N, D n * amplify A ω b n)
  rw [norm_sub_rev] at h1
  have he' := (norm_sub_norm_le ..).trans (hh.trans (add_le_add
    (h1.trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))) h2))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at he'
  have hlow : δ/2 * divMass A * N ≤ ‖∑ n ∈ Ioc 0 N, D n * amplify A ω b n‖ := by
    linarith [mul_le_mul_of_nonneg_left hc hm.le]
  by_contra! h
  have hi := (gram hw).trans (small_pairs hA hb hz hε h)
  have hup := (weighted_cs (N:=N) hD (amplify A ω b)).trans
    (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right hsize (divMass A)) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
  have hbad := (pow_le_pow_left₀ (by positivity) hlow 2).trans hup
  have hl' := mul_lt_mul_of_pos_right hl (show 0 < divMass A * (N:ℝ)^2 by positivity)
  nlinarith [show 0 < divMass A * (N:ℝ)^2 by positivity]

end Katai

/-- A single finite list and a single threshold work uniformly for all
weights and arrays. This is the finite form of the fixed-prime criterion. -/
theorem fixed_prime_criterion {a : ℕ} (ha : 0 < a) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Finset ℕ) (ε : ℝ), 0 < ε ∧
    (∀ p ∈ A, p.Prime ∧ (p:ZMod a) = 1 ∧ M < p) ∧
    ∀ᶠ N : ℕ in atTop, ∀ (D b : ℕ → ℂ), (∀ n, 0 < n → ‖D n‖ ≤ 1) →
    (∀ p ∈ A, PrimeRule D p) → (∀ n, 0 < n → ‖b n‖ ≤ 1) → (∀ n, N < n → b n = 0) →
    δ*N ≤ ‖∑ n ∈ Ioc 0 N, D n * b n‖ →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ε*N < ‖primePair N b p q‖ := by
  have : NeZero a := ⟨ha.ne'⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (8/δ)
  obtain ⟨A,hV,hA⟩ := prime_class_supply (isUnit_one (M:=ZMod a)) (max M m) (64/δ^2)
  have hl := (div_lt_iff₀' (by positivity : 0 < δ^2)).mp hV
  have hV' : 0 < divMass A := (by positivity : 0 < 64/δ^2).trans hV
  have hp : ∀ p ∈ A, p.Prime := fun p h => (hA p h).1
  have hmin (p) (h : p ∈ A) : 2 * (p:ℝ)⁻¹ ≤ δ/4 := by
    have h' : 8/δ < (p:ℝ) := hm.trans (Nat.cast_lt.mpr
      ((le_max_right M m).trans_lt (hA p h).2.2))
    have h'' := (div_lt_iff₀ hδ).mp h'
    rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast (hp p h).pos : (0:ℝ) < p)]
    linarith
  let ε := divMass A / ((#A:ℝ)^2+1)
  have hε : 0 < ε := by unfold ε; positivity
  have hs : (#A:ℝ)^2 * ε ≤ divMass A := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨A,ε,hε,fun p h => ⟨hp p h,(hA p h).2.1,
    (le_max_left M m).trans_lt (hA p h).2.2⟩,?_⟩
  filter_upwards [Katai.variance hp hV',eventually_gt_atTop 0] with N hv hn D b
  exact Katai.extract hn hδ hε hp hV' hl hs hmin hv

end
end AffineElliott
end
