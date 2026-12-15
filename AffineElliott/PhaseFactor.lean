module

public import AffineElliott.DirichletDiff
public import AffineElliott.Agreement

/-! # Complete multiplicative phases specified on the primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {f g : ℕ → ℂ} {n p : ℕ}

theorem Phase.mul (hf : Phase f) (hg : Phase g) : Phase (fun n => f n * g n) :=
  ⟨hf.1.mul hg.1,fun n hn => by rw [norm_mul,hf.2 _ hn,hg.2 _ hn,one_mul]⟩

theorem Phase.bar (hf : Phase f) : Phase (fun n => conj (f n)) := by
  refine ⟨⟨by simp [hf.1.1],fun n hn => ?_,fun m n hm hn => ?_⟩,fun n hn => ?_⟩
  · rw [Complex.norm_conj,hf.2 _ hn]
  · simp only [hf.1.2.2 _ _ hm hn,map_mul]
  rw [Complex.norm_conj,hf.2 _ hn]

theorem Phase.cancel (hf : Phase f) (hn : 0 < n) : f n * conj (f n) = 1 := by
  simp [Complex.mul_conj',hf.2 _ hn]

theorem CompleteDisk.pow (hf : CompleteDisk f) (hn : 0 < n) (a : ℕ) :
    f (n^a) = (f n)^a := by
  induction a with
  | zero => simp [hf.1]
  | succ a ih => rw [pow_succ,hf.2.2 _ _ (pow_pos hn _) hn,ih,pow_succ]

/-- The Euler extension only uses the input function at primes. -/
def fromPrimes (f : ℕ → ℂ) (n : ℕ) : ℂ := n.factorization.prod fun p e => f p ^ e

theorem fromPrimes_prime (f : ℕ → ℂ) (hp : p.Prime) : fromPrimes f p = f p := by
  simp [fromPrimes,Finsupp.prod,Nat.support_factorization,hp.primeFactors,hp.factorization_self]

theorem fromPrimes_mul (f : ℕ → ℂ) {m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    fromPrimes f (n*m) = fromPrimes f n * fromPrimes f m := by
  simp only [fromPrimes,Nat.factorization_mul hn.ne' hm.ne']
  exact Finsupp.prod_add_index' (fun p => pow_zero _) (fun p i j => pow_add _ i j)

theorem fromPrimes_phase (h : ∀ p : ℕ, p.Prime → ‖f p‖ = 1) : Phase (fromPrimes f) := by
  have he (n : ℕ) : ‖fromPrimes f n‖ = 1 := by
    rw [fromPrimes,Finsupp.prod,Nat.support_factorization,norm_prod]
    exact prod_eq_one fun p hp => by rw [norm_pow,h p (Nat.mem_primeFactors.mp hp).1,one_pow]
  exact ⟨⟨by simp [fromPrimes],fun n _ => (he n).le,fun _ _ => fromPrimes_mul f⟩,fun n _ => he n⟩

theorem CompleteDisk.product (hf : CompleteDisk f) (hn : 0 < n) :
    f n = fromPrimes f n := by
  rw [← arithmetic_pos f hn,mult_product (arithmetic_mult hf.disk) hn,
    fromPrimes,Finsupp.prod,Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have h := (Nat.mem_primeFactors.mp hp).1.pos
  rw [arithmetic_pos _ (pow_pos h _),hf.pow h]

theorem CompleteDisk.agree (hf : CompleteDisk f) (hg : CompleteDisk g) (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, f p = g p) : f n = g n := by
  rw [hf.product hn,hg.product hn]
  simp only [fromPrimes,Finsupp.prod,Nat.support_factorization]
  exact prod_congr rfl fun p hp => by rw [h _ hp]

theorem arch_add (s t : ℝ) (n : ℕ) : arch (s+t) n = arch s n * arch t n := by
  simp [arch,add_mul,Complex.exp_add]

end
end AffineElliott
end
