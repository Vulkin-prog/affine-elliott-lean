module

public import AffineElliott.PeriodicForms
public import AffineElliott.CapTail
public import AffineElliott.L1Joint

/-! # Periodic averages for a common set of conductor primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k Q M N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : Finset ℕ}
    {w : ℕ → ℂ} {F : Fin k → ℕ → ℂ} {f : ℕ → ℂ}

/-- A phase which agrees with some character of level dividing Q on the units.
The valuations at primes dividing Q may have any phase weights. -/
def BasedOn (Q : ℕ) (f : ℕ → ℂ) :=
  Phase f ∧ ∃ q : ℕ, 0 < q ∧ q ∣ Q ∧ ∃ χ : DirichletCharacter ℂ q, CharacterAway Q χ f

def capPeriod (M Q J : ℕ) := M * Q^(J+3)

def capWeight (Q J : ℕ) (f : ℕ → ℂ) := periodicLift (Q^(J+3)) f

def blockAverage (a : Fin k → ℕ) (b : Fin k → ℤ) (M Q J : ℕ)
    (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ) :=
  cycle (capPeriod M Q J)
    (periodicProduct (capPeriod M Q J) a b w (fun j => capWeight Q J (F j)))

def capCost (a : Fin k → ℕ) (b : Fin k → ℤ) (J : ℕ) : ℝ :=
  k * (2 * (formSize a b:ℝ)) / 2^J

theorem capPeriod_pos (hM : 0 < M) (hQ : 0 < Q) (J : ℕ) : 0 < capPeriod M Q J :=
  Nat.mul_pos hM (pow_pos hQ _)

theorem capPeriod_dvd {J L : ℕ} (h : J ≤ L) (M Q : ℕ) :
    capPeriod M Q J ∣ capPeriod M Q L :=
  Nat.mul_dvd_mul (dvd_refl M) (pow_dvd_pow Q (by omega))

theorem capPeriod_large (hM : 0 < M) (hQ : 0 < Q) (J : ℕ) :
    Q ≤ capPeriod M Q J :=
  Nat.le_of_dvd (capPeriod_pos hM hQ J)
    (dvd_mul_of_dvd_right (dvd_pow_self Q (by omega : J+3 ≠ 0)) _)

theorem capWeight_disk (hQ : 0 < Q) (hf : Phase f) (J M : ℕ) :
    Weight (capPeriod M Q J) (capWeight Q J f) :=
  (lift_disk (pow_pos hQ _) hf.1.2.1).enlarge (dvd_mul_left _ _)

/-- Ordinary multiplicativity with exact periodic approximations off high
prime powers. This also covers non-unit values and arbitrary prime powers. -/
def StableAt (Q : ℕ) (f : ℕ → ℂ) :=
  MultiplicativeDisk f ∧ ∀ J n : ℕ, 0 < Q → 0 < n → BelowCap Q (J+2) n → capWeight Q J f n = f n

theorem BasedOn.stableAt (hf : BasedOn Q f) : StableAt Q f := by
  refine ⟨hf.1.1.disk,fun J n hQ hn hc => ?_⟩
  obtain ⟨h,q,hq,hd,χ,he⟩ := hf
  let _ : NeZero q := ⟨hq.ne'⟩
  exact he.lift h.1 hQ hd hn hc

theorem StableAt.weight (hf : StableAt Q f) (hQ : 0 < Q) (J M : ℕ) :
    Weight (capPeriod M Q J) (capWeight Q J f) :=
  (lift_disk (pow_pos hQ _) hf.1.2.1).enlarge (dvd_mul_left _ _)

theorem StableAt.loss (hf : StableAt Q f) (hQ : 0 < Q) (J N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖capWeight Q J f n - positivePart f n‖ ≤ 2*N/(2:ℝ)^J := by
  refine cap_error Q J N (fun n _ => (hf.weight hQ J 1).2 n)
    (fun n hn => by rw [positivePart,ite_eq_right hn.ne']; exact hf.1.2.1 n hn) ?_
  intro n hn hc
  rw [positivePart,ite_eq_right hn.ne']
  exact hf.2 J n hQ hn hc

theorem BasedOn.loss (hf : BasedOn Q f) (hQ : 0 < Q) (J N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖capWeight Q J f n - positivePart f n‖ ≤ 2*N/(2:ℝ)^J :=
  hf.stableAt.loss hQ J N

theorem capCost_small (a : Fin k → ℕ) (b : Fin k → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, capCost a b J ≤ ε := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [h.eventually_ge_atTop (k * (2 * (formSize a b:ℝ)) / ε)] with J hj
  rw [capCost,div_le_iff₀ (by positivity),mul_comm ε]
  exact (div_le_iff₀ hε).mp hj

theorem natural_scale (N : ℕ) : InScale (N:ℝ) (Ico N (N+N)) := by
  refine ⟨?_,fun n hn => ?_⟩
  · rw [coe_Ico]
    exact Set.ordConnected_Ico
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  exact ⟨Nat.cast_le.mpr hl,by rw [two_mul]; exact_mod_cast hu.le⟩

def dyadicAverage (a : Fin k → ℕ) (b : Fin k → ℤ) (N : ℕ)
    (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ) :=
  joint a b (fun j => positivePart (F j)) w (Ico N (N+N)) / N

theorem stable_block_sample (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ j, StableAt Q (F j)) (J : ℕ) (hN : formSize a b ≤ N)
    (hd : capPeriod M Q J ∣ N) :
    ‖blockAverage a b M Q J w F - dyadicAverage a b N w F‖ ≤ capCost a b J := by
  let P := capPeriod M Q J
  let G := fun j => capWeight Q J (F j)
  have hN' := lt_of_lt_of_le (formSize_pos a b) hN
  have h₀ : (0:ℝ) < N := by positivity
  have hP := capPeriod_pos hM hQ J
  have hg (j) : Weight P (G j) := (hF j).weight hQ J M
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  have he : blockAverage a b M Q J w F = joint a b G w (Ico N (N+N)) / N := by
    rw [← periodicProduct_joint hP (fun j => (hg j).1) w
      (fun n hn j => (mem_Ioc.mp (h n hn j)).1)]
    have hw' : Weight P w := hw.enlarge (dvd_mul_right _ _)
    rw [cycle_Ico (product_periodic hw'.1 (fun j => (hg j).1) a b) hP N hd,
      mul_div_cancel_left₀ _ (by exact_mod_cast hN'.ne')]
    rfl
  have h₁ := joint_change ha hw h (F:=G) (G:=fun j => positivePart (F j))
    (fun j n _ => (hg j).2 n)
    (fun j n hn => by rw [positivePart,ite_eq_right hn.ne']; exact (hF j).1.2.1 _ hn)
  rw [he,dyadicAverage,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ h₀]
  apply h₁.trans
  rw [← Nat.cast_mul,Nat.floor_natCast]
  refine (sum_le_sum (fun j _ => (hF j).loss hQ J (formSize a b * N))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,capCost,Nat.cast_mul]
  ring

theorem block_sample (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ j, BasedOn Q (F j)) (J : ℕ) (hN : formSize a b ≤ N)
    (hd : capPeriod M Q J ∣ N) :
    ‖blockAverage a b M Q J w F - dyadicAverage a b N w F‖ ≤ capCost a b J :=
  stable_block_sample ha hM hQ hw (fun i => (hF i).stableAt) J hN hd

end
end AffineElliott
end
