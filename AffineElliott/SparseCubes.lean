module

public import AffineElliott.ProductCubes

/-! # Sparse changes on complete affine residue classes -/
open Finset OAI.Erdos3
open scoped BigOperators ComplexConjugate
noncomputable section
namespace AffineElliott.Fibre
@[expose] public section

variable {Q q p s k : ℕ} {v t : ℕ → ℂ}

/-- The exceptional classes need not be distinct. -/
def Sparse (p k : ℕ) (t : ℕ → ℂ) :=
  ∃ r : Fin k → ZMod p, ∀ n : ℕ, (∀ j, (n : ZMod p) ≠ r j) → t n = 1

theorem affine_sparse {a b : Fin k → ZMod p} [Fact p.Prime]
    (ha : ∀ j, a j ≠ 0) (ht : ∀ n : ℕ, (∀ j, a j * n + b j ≠ 0) → t n = 1) :
    Sparse p k t := by
  refine ⟨fun j => -b j / a j,fun n hn => ht n fun j h => hn j ?_⟩
  rw [eq_div_iff (ha j),mul_comm,← add_eq_zero_iff_eq_neg]
  exact h

private theorem count (r : ZMod p) (hp : 0 < p) (hq : 0 < q) (hd : p ∣ q) :
    (∑ n ∈ range q, if (n : ZMod p) = r then (1:ℝ) else 0) / q = 1/(p:ℝ) := by
  let : NeZero p := ⟨hp.ne'⟩
  let u (n : ℕ) := if (n : ZMod p) = r then (1:ℂ) else 0
  have he : Function.Periodic u p := by
    intro n
    simp only [u,Nat.cast_add,ZMod.natCast_self,add_zero]
  have h := cycle_dvd he hq hd
  rw [cycle,cycle,← sum_zmod (q:=p)] at h
  simp only [u,ZMod.natCast_zmod_val,sum_ite_eq',mem_univ,ite_true] at h
  apply Complex.ofReal_injective
  push_cast
  simpa only [apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one] using h

theorem Sparse.deviation_le (hs : Sparse p k t) (hp : 0 < p)
    (hq : 0 < q) (hd : p ∣ q) (ht : Weight q t) :
    deviation q t ≤ 2*k/(p:ℝ) := by
  obtain ⟨r,hr⟩ := hs
  let e (n : ℕ) (j : Fin k) := if (n : ZMod p) = r j then (1:ℝ) else 0
  have hn (n j) : 0 ≤ e n j := by unfold e; split <;> simp
  have bound (n) : ‖t n - 1‖ ≤ 2 * ∑ j, e n j := by
    by_cases h : ∀ j, (n : ZMod p) ≠ r j
    · rw [hr n h,sub_self,norm_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hn _ _)
    push Not at h
    obtain ⟨j,hj⟩ := h
    have hh := single_le_sum (f:=e n) (fun i _ => hn n i) (mem_univ j)
    rw [show e n j = 1 by simp [e,hj]] at hh
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [ht.2 n])
  unfold deviation
  apply (div_le_div_of_nonneg_right (sum_le_sum fun n _ => bound n) (Nat.cast_nonneg _)).trans_eq
  rw [← mul_sum,sum_comm,mul_div_assoc,sum_div]
  simp only [e,count _ hp hq hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem scale {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ) (a : ℂ) (u : G → ℂ) :
    gowersMoment (d+1) (fun x => a * u x) =
      (‖a‖:ℂ)^(2^(d+1)) * gowersMoment (d+1) u := by
  induction d generalizing a u with
  | zero =>
    rw [gowersMoment_one,gowersMoment_one,← mul_expect,star_mul]
    have ha : a * star a = (‖a‖:ℂ)^2 := by
      rw [Complex.star_def,Complex.mul_conj']
    rw [Nat.zero_add,pow_one,← ha]
    ring
  | succ d ih =>
    rw [gowersMoment,gowersMoment,mul_expect]
    refine expect_congr rfl fun h _ => ?_
    have e : multiplicativeDerivative (fun x => a*u x) h =
        fun x => (a * star a) * multiplicativeDerivative u h x := by
      funext x
      rw [multiplicativeDerivative,multiplicativeDerivative,star_mul]
      ring
    rw [e,ih,norm_mul,norm_star,Complex.ofReal_mul,← sq,← pow_mul,← pow_succ']

theorem moment_scale (d Q : ℕ) (v : ℕ → ℂ) (a : ℂ) :
    moment (d+1) Q (fun n => v n * a) = (‖a‖:ℂ)^(2^(d+1)) * moment (d+1) Q v := by
  by_cases h : Q = 0
  · simp [moment,h]
  let : NeZero Q := ⟨h⟩
  rw [moment_eq,moment_eq,← scale]
  simp only [mul_comm a]

/-- The small-prime factor and a finite set of new prime-power readings.
Every new factor differs from one on at most k classes modulo its prime. -/
structure Reading (k W : ℕ) where
  Q : ℕ
  P : Finset ℕ
  depth : ℕ → ℕ
  T : ℕ → ℕ → ℂ
  U : ℕ → ℂ
  positive : 0 < Q
  small : Weight Q U
  prime : ∀ p ∈ P, p.Prime
  large : ∀ p ∈ P, W < p
  coprime : ∀ p ∈ P, ¬ p ∣ Q
  disk : ∀ p ∈ P, Weight (p^(depth p + 1)) (T p)
  sparse : ∀ p ∈ P, Sparse p k (T p)

namespace Reading

variable {W : ℕ} (r : Reading k W)

def modulus := r.Q * ∏ p ∈ r.P, p^(r.depth p + 1)
def scalar := ∏ p ∈ r.P, cycle (p^(r.depth p + 1)) (r.T p)
def row (n : ℕ) := r.U n * ∏ p ∈ r.P, r.T p n
def residual (n : ℕ) := r.U n * ((∏ p ∈ r.P, r.T p n) - r.scalar)

theorem scalar_bound : ‖r.scalar‖ ≤ 1 := by
  rw [scalar,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp =>
    cycle_norm (pow_pos (r.prime p hp).pos _) (r.disk p hp).2

theorem compare {u : ℕ → ℂ} (hu : Weight r.Q u) (s : ℕ) :
    ‖moment s r.modulus (fun n => u n + r.row n) -
      moment s r.Q (fun n => u n + r.U n * r.scalar)‖ ≤
      cost s 2 * (4*k)^2 * ∑ p ∈ r.P, 1/(p:ℝ)^2 := by
  let m (p : ℕ) := p^(r.depth p+1)
  have hm (p) (hp : p ∈ r.P) : 0 < m p := pow_pos (r.prime p hp).pos _
  have hc (p) (hp : p ∈ r.P) : r.Q.Coprime (m p) :=
    ((r.prime p hp).coprime_iff_not_dvd.mpr (r.coprime p hp)).symm.pow_right _
  have hp (p) (ep : p ∈ r.P) (l) (el : l ∈ r.P) (hne : p ≠ l) : (m p).Coprime (m l) :=
    (((Nat.coprime_primes (r.prime p ep) (r.prime l el)).mpr hne).pow_left _).pow_right _
  have hd (p) (ep : p ∈ r.P) : deviation (m p) (r.T p) ≤ 2*k/(p:ℝ) :=
    (r.sparse p ep).deviation_le (r.prime p ep).pos (hm p ep)
      (dvd_pow_self p (Nat.succ_ne_zero _)) (r.disk p ep)
  refine (product s r.positive hu r.small hm hc hp r.disk hd).trans_eq ?_
  rw [mul_assoc (cost s 2)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem bounds (d : ℕ) :
    ‖moment (d+1) r.modulus r.row - (‖r.scalar‖:ℂ)^(2^(d+1)) *
        moment (d+1) r.Q r.U‖ ≤ cost (d+1) 2 * (4*k)^2 * ∑ p ∈ r.P, 1/(p:ℝ)^2 ∧
    ‖moment (d+1) r.modulus r.residual‖ ≤
      cost (d+1) 2 * (4*k)^2 * ∑ p ∈ r.P, 1/(p:ℝ)^2 := by
  constructor
  · have hz : Weight r.Q (fun _ => 0) := ⟨fun _ => rfl,fun _ => by simp⟩
    simpa only [zero_add,moment_scale] using r.compare hz (d+1)
  · let u := fun n => -(r.U n * r.scalar)
    have hu : Weight r.Q u := by
      constructor
      · intro n
        simp only [u,r.small.1 n]
      · intro n
        unfold u
        rw [norm_neg,norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) r.scalar_bound).trans (r.small.2 _)
    have e (n) : u n + r.row n = r.residual n := by
      unfold u row residual
      ring
    have e' (n) : u n + r.U n * r.scalar = 0 := neg_add_cancel _
    have h := r.compare hu (d+1)
    simp only [e,e'] at h
    have hz : moment (d+1) r.Q (fun _ => 0) = 0 := by
      simpa using moment_scale d r.Q (fun _ => 1) 0
    rwa [hz,sub_zero] at h

end Reading
end
end AffineElliott.Fibre
end
