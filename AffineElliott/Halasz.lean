module

public import AffineElliott.Cutoff
public import OAI.NumberTheory.TwoPoint.Halasz.HalaszMeanValue

/-! # A uniform Halász bound at the integer cutoff and Mertens in bands -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.TwoPointCorrelations

/-- Complete multiplicativity on positive arguments with values in the closed disk. -/
def CompleteDisk (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ n m, 0 < n → 0 < m → f (n*m) = f n*f m

/-- A phase function is required to be unimodular on the positive integers only. -/
def Phase (f : ℕ → ℂ) : Prop :=
  CompleteDisk f ∧ ∀ n, 0 < n → ‖f n‖ = 1

def arch (t : ℝ) (n : ℕ) := Complex.exp (↑(t * log (n:ℝ)) * Complex.I)

theorem CompleteDisk.disk {f : ℕ → ℂ} (hf : CompleteDisk f) : MultiplicativeDisk f :=
  ⟨hf.1,hf.2.1,fun n m hn hm _ => hf.2.2 n m hn hm⟩

theorem CompleteDisk.mul {f g : ℕ → ℂ} (hf : CompleteDisk f) (hg : CompleteDisk g) :
    CompleteDisk (fun n => f n * g n) := by
  refine ⟨by simp [hf.1,hg.1],fun n hn => ?_,fun n m hn hm => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 n hn)).trans (hf.2.1 n hn)
  · simp only [hf.2.2 n m hn hm,hg.2.2 n m hn hm]
    ring

theorem arch_eq {n : ℕ} (hn : 0 < n) (t : ℝ) :
    arch t n = (n:ℂ)^((t:ℂ)*Complex.I) := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero h,← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n),arch,Complex.ofReal_mul]
  congr 1
  ring

theorem arch_phase (t : ℝ) : Phase (arch t) := by
  have hu (n : ℕ) : ‖arch t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨⟨by simp [arch],fun n _ => (hu n).le,fun n m hn hm => ?_⟩,fun n _ => hu n⟩
  simp only [arch,Nat.cast_mul,log_mul (by positivity : (n:ℝ) ≠ 0)
    (by positivity : (m:ℝ) ≠ 0),mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem twist_disk {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) :
    CompleteDisk (twist χ s) := by
  refine ⟨by simp [twist],fun n hn => twist_norm χ s hn,fun n m hn hm => ?_⟩
  unfold twist
  rw [← arch_eq (Nat.mul_pos hn hm),← arch_eq hn,← arch_eq hm,
    (arch_phase s).1.2.2 n m hn hm,Nat.cast_mul,map_mul]
  ring

theorem twist_dist {q : ℕ} (χ : DirichletCharacter ℂ q) (s t : ℝ) (f : ℕ → ℂ) (Y : ℝ) :
    distSq (fun n => f n * twist χ s n) (arch t) Y =
    distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) Y := by
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_filter.mp hp).2.pos
  have e : arch s p * conj (arch t p) = conj (arch (t-s) p) := by
    simp only [arch,← Complex.exp_conj,← Complex.exp_add,map_mul,
      Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_sub,map_sub]
    congr 1
    ring
  simp only [twist,← arch_eq h,MulChar.ringHomComp_apply,starRingEnd_self_apply,
    map_mul,starRingEnd_self_apply,← e]
  ring_nf

theorem primes_sieve (Y : ℝ) : primes Y = sievePrimesUpTo Y := by
  ext p
  simp only [primes,sievePrimesUpTo,mem_filter,mem_range,mem_Iic,Nat.lt_succ_iff]

theorem band_mertens : ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
    |(∑ p ∈ primes Q \ primes P, 1 / (p:ℝ)) - (log (log Q) - log (log P))| ≤ C := by
  simpa only [primes_sieve,mrtPrimeBand] using mrt_prime_band_mertens

/-- The height (log N)^8 comes from the proved two-point estimate. The coefficient
and starting threshold are uniform in the function. -/
theorem complete_halasz : ∃ C N₀ : ℝ, 0 < C ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ f, CompleteDisk f → ∀ M : ℝ, 0 ≤ M →
      (∀ t : ℝ, |t| ≤ (log N)^8 → M ≤ distSq f (arch t) N) →
      ‖∑ n ∈ Ioc 0 N, f n‖ ≤ C * N *
        ((M+1) * exp (-M) + log (log N) / log N) := by
  obtain ⟨C,N₀,hC,h⟩ := halasz_mean_value
  refine ⟨C,N₀,hC,fun N hN f hf M hM hd => ?_⟩
  rw [show Ioc 0 N = Icc 1 N by ext n; simp; omega]
  apply h N hN f hf.1 hf.2.2 hf.2.1 M hM
  intro t ht
  have e := hd t (abs_le.mpr ht)
  simpa only [distSq,primes,Nat.floor_natCast,squaredDistance,primesUpTo,arch,mrtArchimedeanTwist] using e

end
end AffineElliott
end
