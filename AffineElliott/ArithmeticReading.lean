module

public import AffineElliott.HaarRate
public import AffineElliott.ValuationCubes
public import AffineElliott.ArithmeticCubes

/-! # The arithmetic product as a system of sparse readings

Use an independent cap of depth J at each new prime and keep the old cap at
the primes up to W. A site agrees with the uncapped one unless the input has
a prime divisor up to z to at least the power J+2.
-/
open Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
namespace AffineElliott.Fibre
@[expose] public section

/-- Data at the split in Section 7. The prime band may be empty. There is no
separation requirement on the roots modulo a prime in the band. -/
structure Split (k : ℕ) where
  a : Fin k → ℕ
  b : Fin k → ℤ
  M : ℕ
  W : ℕ
  z : ℝ
  s : Fin k → GeneralSite
  c : Fin k → Candidate
  w : ℕ → ℂ
  forms : Forms a b
  pos : 0 < M
  weight : Weight M w
  low : LowLevel M W
  split : (W:ℝ) ≤ z
  conductors : ∀ j, (c j).q ≤ W
  slopes : ∀ p ∈ primeBand W z, ∀ j, ¬p ∣ a j

namespace Split

variable {k : ℕ} (r : Split k)

theorem disk (j : Fin k) : MultiplicativeDisk (siteRatio r.s r.c j) :=
  (r.s j).mult.ratio (r.c j).phase

theorem prime (p) (h : p ∈ primeBand r.W r.z) : p.Prime :=
  ((mem_primeBand r.split).mp h).1

def level (J : ℕ) : Reading k r.W where
  Q := capModulus r.M r.W J
  P := primeBand r.W r.z
  depth := fun _ => J+2
  T := fun p => test r.a r.b p J (siteRatio r.s r.c)
  U := capRow r.a r.b r.M r.W J r.s r.c r.w
  positive := capModulus_pos r.pos _ _
  small := capRow_weight r.a r.b J r.weight r.conductors
  prime := r.prime
  large := fun _ h => ((mem_primeBand r.split).mp h).2.1
  coprime := fun _ h => (primeBand_good r.split r.low J _ h).2
  disk := fun _ h => test_weight _ _ (r.prime _ h) r.disk J
  sparse := fun p h => test_sparse (r.prime _ h) (r.slopes p h) r.disk r.b J

/-- The p-adic mean at p uses a common input for every site. -/
def theta (p : ℕ) : ℂ :=
  finiteMean r.a r.b 1 p (fun _ => 1) (fun j => power p (siteRatio r.s r.c j))

def scalar := ∏ p ∈ primeBand r.W r.z, r.theta p

theorem theta_limit (p) (h : p ∈ primeBand r.W r.z) :
    Tendsto (fun J => cycle (p^(J+3)) (test r.a r.b p J (siteRatio r.s r.c)))
      atTop (𝓝 (r.theta p)) := by
  simp only [test_average,theta]
  exact stable_finiteMean_limit r.forms one_pos (r.prime p h).pos (Weight.unit 1)
    (fun j => power_stable (r.prime p h) (r.disk j))

theorem scalar_limit : Tendsto (fun J => (r.level J).scalar) atTop (𝓝 r.scalar) :=
  tendsto_finsetProd _ fun p hp => r.theta_limit p hp

theorem scalar_bound : ‖r.scalar‖ ≤ 1 :=
  le_of_tendsto r.scalar_limit.norm (Eventually.of_forall fun J => (r.level J).scalar_bound)

def site (J : ℕ) (j : Fin k) (m : ℕ) :=
  cappedSite (r.s j) (r.c j) r.W J m *
    ∏ p ∈ primeBand r.W r.z, capWeight p J (power p (siteRatio r.s r.c j)) m

theorem site_bound (J : ℕ) (j : Fin k) (m : ℕ) : ‖r.site J j m‖ ≤ 1 := by
  rw [site,norm_mul,norm_prod]
  have h := ((r.s j).factorial_stable (r.conductors j)).weight r.W.factorial_pos J r.M
  apply (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (h.2 m)).trans
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp =>
    ((power_stable (r.prime p hp) (r.disk j)).weight (r.prime p hp).pos J 1).2 m

theorem site_exact (J : ℕ) (j : Fin k) (m : ℕ) (hm : 0 < m)
    (h : BelowCap ⌊r.z⌋₊.factorial (J+2) m) :
    r.site J j m = positivePart ((r.s j).finitePart (r.c j) r.z) m := by
  have hz := (Nat.cast_nonneg r.W).trans r.split
  have mono (q : ℕ) (hq : q ∣ ⌊r.z⌋₊.factorial) : BelowCap q (J+2) m := by
    intro p hp
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact h p (Nat.mem_primeFactors.mpr ⟨pr,hd.trans hq,(Nat.factorial_pos _).ne'⟩)
  have hw : r.W.factorial ∣ ⌊r.z⌋₊.factorial := Nat.factorial_dvd_factorial (Nat.le_floor r.split)
  rw [site,positivePart,ite_eq_right hm.ne',cappedSite,
    ((r.s j).factorial_stable (r.conductors j)).2 J m r.W.factorial_pos hm (mono _ hw)]
  have hf := r.disk j
  unfold siteRatio at hf
  rw [GeneralSite.finitePart,GeneralSite.finitePart,
    lowPart_product hf hm hz,lowPart_product hf hm (Nat.cast_nonneg r.W),
    ← prod_sdiff (primes_mono r.split),mul_comm (∏ p ∈ _ \ _, _),mul_assoc]
  congr 1
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have pr := r.prime p hp
  have hd := Nat.dvd_factorial pr.pos (Nat.le_floor ((mem_primeBand r.split).mp hp).2.2)
  exact (power_stable pr (r.disk j)).2 J m pr.pos hm (mono _ hd)

theorem site_loss (J : ℕ) (j : Fin k) (N : ℕ) :
    (∑ m ∈ Ioc 0 N, ‖r.site J j m - positivePart ((r.s j).finitePart (r.c j) r.z) m‖) ≤
      2*N/(2:ℝ)^J :=
  cap_error ⌊r.z⌋₊.factorial J N (fun m _ => r.site_bound J j m)
    (fun m _ => positivePart_bound ((r.s j).finite_disk _ _).2.1 m) (r.site_exact J j)

theorem row_eq (J : ℕ) {n : ℕ} (hn : ∀ j, 0 < lin (r.a j) (r.b j) n) :
    (r.level J).row n = r.w n * ∏ j, r.site J j (lin (r.a j) (r.b j) n) := by
  change capRow _ _ _ _ _ _ _ _ n *
    (∏ p ∈ primeBand r.W r.z, test r.a r.b p J (siteRatio r.s r.c) n) = _
  rw [capRow_identity r.pos _ _ _ _ _ r.conductors hn]
  simp only [site]
  rw [prod_mul_distrib,mul_assoc]
  congr 1
  congr 1
  rw [Finset.prod_comm]
  refine prod_congr rfl fun p hp => ?_
  have pr := r.prime p hp
  simp only [test,capWeight]
  rw [periodicProduct_eq (pow_pos pr.pos (J+3))
    (fun j => lift_periodic _ _) _ hn,one_mul]

theorem row_weight (J : ℕ) : Weight (r.level J).modulus (r.level J).row :=
  combine (r.level J).small (r.level J).disk

theorem modulus_pos (J : ℕ) : 0 < (r.level J).modulus :=
  Nat.mul_pos (r.level J).positive (prod_pos fun p hp =>
    pow_pos ((r.level J).prime p hp).pos _)

end Split
end
end AffineElliott.Fibre
end
