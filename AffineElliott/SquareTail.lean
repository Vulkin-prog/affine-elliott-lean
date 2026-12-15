module

public import AffineElliott.CapTail
public import AffineElliott.TruncatedPhase

/-! # Exceptional square divisors and reduction on the remaining integers -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {n m d p W : ℕ} {z : ℝ} {f : ℕ → ℂ}

def NoLargeSquare (W n : ℕ) := ∀ p : ℕ, p.Prime → W < p → ¬p^2 ∣ n

theorem NoLargeSquare.dvd (h : NoLargeSquare W n) (hd : d ∣ n) : NoLargeSquare W d :=
  fun p hp he e => h p hp he (e.trans hd)

theorem NoLargeSquare.pow_le (h : NoLargeSquare W n) (hn : 0 < n) (hp : p.Prime)
    (hw : W < p) : n.factorization p ≤ 1 := by
  have he := h p hp hw
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at he
  omega

theorem NoLargeSquare.mul (h : NoLargeSquare W n) (h' : NoLargeSquare W m)
    (hc : n.Coprime m) : NoLargeSquare W (n*m) := by
  intro p hp hw he
  by_cases e : p ∣ n
  · have g := hc.of_dvd_left e
    exact h p hp hw ((g.pow_left 2).dvd_of_dvd_mul_right he)
  exact h' p hp hw (((hp.coprime_iff_not_dvd.mpr e).pow_left 2).dvd_of_dvd_mul_left he)

def squareLoss (W n : ℕ) : ℝ := if NoLargeSquare W n then 0 else 1

theorem squareLoss_nonneg (W n : ℕ) : 0 ≤ squareLoss W n :=
  ite_nonneg le_rfl zero_le_one

theorem squareLoss_total (hW : 0 < W) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, squareLoss W n ≤ N/(W:ℝ) := by
  let A (p n : ℕ) : ℝ := if p^2 ∣ n then 1 else 0
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ p ∈ Ioc W N, A p n := by
      refine sum_le_sum fun n hn => ?_
      have hz (p) : 0 ≤ A p n := by unfold A; split <;> simp
      unfold squareLoss
      split
      · exact sum_nonneg fun p _ => hz p
      next e =>
        unfold NoLargeSquare at e
        push Not at e
        obtain ⟨p,hp,hw,he⟩ := e
        have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans he
        have hh : p ∈ Ioc W N :=
          mem_Ioc.mpr ⟨hw,(Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2⟩
        exact (by simp [A,he] : 1 ≤ A p n).trans (single_le_sum (fun q _ => hz q) hh)
    _ ≤ (N:ℝ) * ∑ p ∈ Ioc W N, 1/(p:ℝ)^2 := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun p hp => ?_
      simpa [A,div_eq_mul_inv] using multiples_sum N (pow_pos (hW.trans (mem_Ioc.mp hp).1) 2)
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (square_reciprocal_tail hW (fun _ h => (mem_Ioc.mp h).1))
      (Nat.cast_nonneg N)).trans_eq (by ring)

def highPrime (W : ℕ) (f : ℕ → ℂ) (p : ℕ) := if W < p then f p else 1

def squareModel (W : ℕ) (f : ℕ → ℂ) := fromPrimes (highPrime W f)

theorem squareModel_complete (W : ℕ) (hf : MultiplicativeDisk f) : CompleteDisk (squareModel W f) := by
  refine ⟨by simp [squareModel,fromPrimes],fun n _ => ?_,fun _ _ => fromPrimes_mul _⟩
  rw [squareModel,fromPrimes,Finsupp.prod,Nat.support_factorization,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  rw [norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  unfold highPrime
  split
  · exact hf.2.1 _ (Nat.mem_primeFactors.mp hp).1.pos
  exact norm_one.le

theorem mult_prime_product (hf : MultiplicativeDisk f) (hn : 0 < n) :
    f n = ∏ p ∈ n.primeFactors, f (p^n.factorization p) := by
  rw [← arithmetic_pos f hn,mult_product (arithmetic_mult hf) hn]
  exact prod_congr rfl fun p hp => arithmetic_pos _ (pow_pos (Nat.mem_primeFactors.mp hp).1.pos _)

theorem squareModel_exact (hf : MultiplicativeDisk f) (hn : 0 < n)
    (h : NoLargeSquare W n) : squareModel W f n = f (rough W n) := by
  have hu := (parts_pos W hn).2
  have hd : rough W n ∣ n := ⟨_,(parts_mul W hn).symm.trans (mul_comm _ _)⟩
  have hs : (rough W n).primeFactors ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨pr,hp,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,hp.trans hd,hn.ne'⟩
  rw [mult_prime_product hf hu,prod_subset hs]
  · rw [squareModel,fromPrimes,Finsupp.prod,Nat.support_factorization]
    refine prod_congr rfl fun p hp => ?_
    simp only [factor_rough,highPrime,Nat.cast_le]
    by_cases he : W < p
    · have hg := h.pow_le hn (Nat.mem_primeFactors.mp hp).1 he
      have hl := prime_power_pos hp
      simp [he,not_le.mpr he,show n.factorization p = 1 by omega]
    · simp [he,le_of_not_gt he,hf.1]
  intro p hp he
  have h₀ : (rough W n).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [h₀,pow_zero,hf.1]

end
end AffineElliott
end
