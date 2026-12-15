module

public import AffineElliott.PrimeBand

/-! # Independent first digits above a fixed residue system -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M N W Q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {S : Finset ℕ} {w : ℕ → ℂ} {F Z : Fin k → ℕ → ℂ}

def withDigits (F Z : Fin k → ℕ → ℂ) (S : Finset ℕ) (j : Fin k) (n : ℕ) :=
  F j n * ∏ p ∈ S, digit p (Z j p) n

theorem withDigits_weight (hF : ∀ j, Weight Q (F j))
    (hZ : ∀ p ∈ S, ∀ j, ‖Z j p‖ ≤ 1) (j : Fin k) :
    Weight (modulus Q S) (withDigits F Z S j) := by
  have h0 := (hF j).enlarge (show Q ∣ modulus Q S from dvd_mul_right _ _)
  have hp (p) (he : p ∈ S) := (digit_disk (hZ p he j) p).enlarge
    (show p ∣ modulus Q S from dvd_mul_of_dvd_right (dvd_prod_of_mem id he) _)
  constructor
  · intro n
    exact congrArg₂ (· * ·) (h0.1 n) (prod_congr rfl fun p he => (hp p he).1 n)
  · intro n
    rw [withDigits,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h0.2 n)).trans
      (prod_unit_bound fun p he => (hp p he).2 _)

theorem exact_cycle_sample (ha : Forms a b) (hQ : 0 < Q) (hw : Weight Q w)
    (hF : ∀ j, Weight Q (F j)) (hN : formSize a b ≤ N) (hd : Q ∣ N) :
    cycle Q (periodicProduct Q a b w F) = joint a b F w (Ico N (N+N)) / N := by
  have hp := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  have hn := (formSize_pos a b).trans_le hN
  rw [← periodicProduct_joint hQ (fun j => (hF j).1) w
      (fun n hn j => (mem_Ioc.mp (hp n hn j)).1),
    cycle_Ico (product_disk hw hF a b).1 hQ N hd,
    mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]

theorem digit_product_sample (ha : Forms a b) (hQ : 0 < Q) (hw : Weight Q w)
    (hF : ∀ j, Weight Q (F j)) (hN : formSize a b ≤ N)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ Q) (hZ : ∀ p ∈ S, ∀ j, ‖Z j p‖ ≤ 1)
    (hd : modulus Q S ∣ N) :
    joint a b (withDigits F Z S) w (Ico N (N+N)) / N =
      cycle Q (periodicProduct Q a b w F) * ∏ p ∈ S, digitMean a b p Z := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [modulus,prod_empty,mul_one] at hd
    simpa [show withDigits F Z ∅ = F by funext j n; simp [withDigits]] using (exact_cycle_sample ha hQ hw hF hN hd).symm
  | @insert p S hn ih =>
    obtain ⟨hp,hp'⟩ := hs p (mem_insert_self _ _)
    have hs' (l) (hl : l ∈ S) := hs l (mem_insert_of_mem hl)
    have hz (l) (hl : l ∈ S) := hZ l (mem_insert_of_mem hl)
    have hc : (modulus Q S).Coprime p := by
      apply Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr hp').symm
      exact Nat.Coprime.prod_left fun l hl =>
        (Nat.coprime_primes (hs' l hl).1 hp).mpr fun e => hn (e ▸ hl)
    have hm := modulus_pos hQ (fun _ h => (hs' _ h).1)
    have hw' := hw.enlarge (show Q ∣ modulus Q S from dvd_mul_right _ _)
    have hF' := withDigits_weight hF hz
    have he : modulus Q (insert p S) = modulus Q S * p := by
      rw [modulus,modulus,prod_insert hn]
      ring
    rw [he] at hd
    have hd' := (dvd_mul_right _ _).trans hd
    have hprod := independent_sample ha hm hp.pos hc hw' hF'
      (fun j => digit_disk (hZ p (mem_insert_self _ _) j) p) hN hd
    rw [exact_cycle_sample ha hm hw' hF' hN hd', ih hs' hz hd'] at hprod
    have hsteps : withDigits F Z (insert p S) =
        fun j n => withDigits F Z S j n * digit p (Z j p) n := by
      funext j n
      rw [withDigits,withDigits,prod_insert hn]
      ring
    rw [hsteps,← hprod, prod_insert hn, digitMean]
    ring

def LowLevel (M W : ℕ) := 0 < W ∧ ∀ p, Nat.Prime p → p ∣ M → p ≤ W

theorem LowLevel.of_le (hM : 0 < M) (hm : M ≤ W) : LowLevel M W :=
  ⟨hM.trans_le hm, fun _ _ hd => (Nat.le_of_dvd hM hd).trans hm⟩

theorem LowLevel.cap (hm : LowLevel M W) (J : ℕ) :
    LowLevel (capPeriod M W.factorial J) W := by
  refine ⟨hm.1,fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h|h
  · exact hm.2 _ hp h
  exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow h)

theorem primeBand_good {z : ℝ} (hz : (W:ℝ) ≤ z) (hw : LowLevel M W)
    (J : ℕ) (p : ℕ) (hp : p ∈ primeBand W z) :
    p.Prime ∧ ¬p ∣ capPeriod M W.factorial J := by
  obtain ⟨pr,hl,_⟩ := (mem_primeBand hz).mp hp
  exact ⟨pr,fun h => (not_le.mpr hl) ((hw.cap J).2 _ pr h)⟩

def cappedSite (s : GeneralSite) (c : Candidate) (W J : ℕ) :=
  capWeight W.factorial J (s.finitePart c W)

def capRow (a : Fin k → ℕ) (b : Fin k → ℤ) (M W J : ℕ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :=
  periodicProduct (capPeriod M W.factorial J) a b w (fun j => cappedSite (s j) (c j) W J)

theorem capRow_weight (a : Fin k → ℕ) (b : Fin k → ℤ) (J : ℕ)
    {s : Fin k → GeneralSite} {c : Fin k → Candidate}
    (hw : Weight M w) (hq : ∀ j, (c j).q ≤ W) :
    Weight (capPeriod M W.factorial J) (capRow a b M W J s c w) :=
  product_disk (hw.enlarge (dvd_mul_right _ _))
    (fun j => ((s j).factorial_stable (hq j)).weight W.factorial_pos J M) a b

end
end AffineElliott
end
