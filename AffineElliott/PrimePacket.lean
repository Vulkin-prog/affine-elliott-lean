module

public import AffineElliott.MeanProduct
public import AffineElliott.FullTwist

/-! # Splitting a finite set of free valuation phases into single primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M Q p : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {u : ℂ}
    {f g : ℕ → ℂ} {w : ℕ → ℂ} {F Z : Fin k → ℕ → ℂ} {S : Finset ℕ}

def valuationPhase (p : ℕ) (u : ℂ) (n : ℕ) := u^(n.factorization p)

def packet (S : Finset ℕ) (z : ℕ → ℂ) (n : ℕ) :=
  ∏ p ∈ S, valuationPhase p (z p) n

def modulus (Q : ℕ) (S : Finset ℕ) := Q * ∏ p ∈ S, p

theorem valuation_phase (p : ℕ) (hu : ‖u‖ = 1) : Phase (valuationPhase p u) := by
  have e (n : ℕ) : ‖valuationPhase p u n‖ = 1 := by simp [valuationPhase,hu]
  refine ⟨⟨by simp [valuationPhase],fun n _ => (e n).le,fun n m hn hm => ?_⟩,fun n _ => e n⟩
  simp [valuationPhase,Nat.factorization_mul hn.ne' hm.ne',pow_add]

theorem valuation_based (p : ℕ) (hu : ‖u‖ = 1) : BasedOn p (valuationPhase p u) := by
  refine ⟨valuation_phase _ hu,1,one_pos,one_dvd _,1,?_⟩
  intro r hr h
  have he : r.factorization p = 0 := by
    rw [hr.factorization]
    have hh : r ≠ p := by rintro rfl; exact h (dvd_refl _)
    simp [Ne.symm hh]
  rw [valuationPhase,he,pow_zero,Subsingleton.elim (r:ZMod 1) 1,map_one]

theorem packet_prime (S : Finset ℕ) (z : ℕ → ℂ) (hp : p.Prime) :
    packet S z p = if p ∈ S then z p else 1 := by
  have e (r : ℕ) (h : r ≠ p) : valuationPhase r (z r) p = 1 := by
    simp [valuationPhase,hp.factorization,h]
  by_cases h : p ∈ S
  · rw [packet,prod_eq_single_of_mem p h (fun r _ => e r),valuationPhase,hp.factorization_self,
      pow_one,ite_eq_left h]
  rw [ite_eq_right h,packet]
  exact prod_eq_one fun r hr => e r (by rintro rfl; contradiction)

theorem packet_phase {z : ℕ → ℂ} (hz : ∀ p ∈ S, ‖z p‖ = 1) : Phase (packet S z) := by
  have h (n : ℕ) (hn : 0 < n) : ‖packet S z n‖ = 1 := by
    rw [packet,norm_prod]
    exact prod_eq_one fun p hp => (valuation_phase _ (hz p hp)).2 n hn
  refine ⟨⟨?_,fun n hn => (h n hn).le,fun n m hn hm => ?_⟩,h⟩
  · exact prod_eq_one fun p hp => (valuation_phase _ (hz p hp)).1.1
  rw [packet,packet,packet,← prod_mul_distrib]
  exact prod_congr rfl fun p hp => (valuation_phase _ (hz p hp)).1.2.2 n m hn hm

theorem extend_packet (hf : BasedOn Q f) (hg : ∀ p ∈ S, ‖g p‖ = 1) :
    BasedOn (modulus Q S) (fun n => f n * packet S g n) := by
  obtain ⟨h,q,hq,hd,χ,he⟩ := hf
  refine ⟨h.mul (packet_phase hg),q,hq,dvd_mul_of_dvd_left hd _,χ,?_⟩
  intro p hp h
  have hm : p ∉ S := fun e => h (dvd_mul_of_dvd_right (dvd_prod_of_mem id e) _)
  simp only [packet_prime S g hp,ite_eq_right hm,mul_one]
  exact he _ hp (fun k => h (dvd_mul_of_dvd_left k _))

theorem modulus_pos (hQ : 0 < Q) (hs : ∀ p ∈ S, p.Prime) : 0 < modulus Q S :=
  Nat.mul_pos hQ (prod_pos fun p hp => (hs p hp).pos)

theorem modulus_coprime (h : ∀ r ∈ S, r.Prime) (hp : p.Prime) (he : ¬p ∣ M*Q)
    (hn : p ∉ S) : (M*modulus Q S).Coprime p := by
  rw [modulus,← mul_assoc]
  apply Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr he).symm
  exact Nat.coprime_prod_left_iff.mpr fun r hr =>
    (Nat.coprime_primes (h r hr) hp).mpr (by rintro rfl; contradiction)

def primeMean (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ) (Z : Fin k → ℕ → ℂ) :=
  finiteMean a b 1 p (fun _ => 1) (fun j => valuationPhase p (Z j p))

theorem finiteMean_packet (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q)
    (hw : Weight M w) (hF : ∀ j, BasedOn Q (F j))
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ M*Q) (hz : ∀ j, ∀ p ∈ S, ‖Z j p‖ = 1) :
    finiteMean a b M (modulus Q S) w (fun j n => F j n * packet S (Z j) n) =
      finiteMean a b M Q w F * ∏ p ∈ S, primeMean a b p Z := by
  induction S using Finset.induction_on with
  | empty => simp [modulus,packet]
  | @insert p S hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have h (r) (hr : r ∈ S) := hs r (mem_insert_of_mem hr)
    have h' (j) (r) (hr : r ∈ S) := hz j r (mem_insert_of_mem hr)
    have hu (j) := hz j p (mem_insert_self _ _)
    have ht : modulus Q (insert p S) = modulus Q S * p := by rw [modulus,modulus,prod_insert hn]; ring
    have eg (j) (n) : F j n * packet (insert p S) (Z j) n =
        F j n * packet S (Z j) n * valuationPhase p (Z j p) n := by
      rw [packet,packet,prod_insert hn]; ring
    have hfg (j) := extend_packet (hF j) (hz j)
    simp_rw [ht,eg] at hfg ⊢
    rw [finiteMean_mul ha hM (modulus_pos hQ (fun r hr => (h r hr).1)) hp.1.pos
      (modulus_coprime (fun r hr => (h r hr).1) hp.1 hp.2 hn) hw
      (fun j => extend_packet (hF j) (h' j)) (fun j => valuation_based p (hu j)) hfg,
      ih h h',prod_insert hn]
    unfold primeMean
    ring

end
end AffineElliott
end
