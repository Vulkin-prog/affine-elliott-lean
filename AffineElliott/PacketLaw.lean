module

public import AffineElliott.PrimePacket
public import AffineElliott.ResidueApprox
public import AffineElliott.SignTwist

/-! # Exact residue factor for Archimedean tests of rough parts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {S : Finset ℕ}
    {Z : Fin k → ℕ → ℂ} {y z : ℝ} {n : ℕ}

theorem one_based (q : ℕ) : BasedOn q (fun _ => 1) :=
  ⟨unit_phase,1,one_pos,one_dvd _,1,fun p _ _ => by rw [Subsingleton.elim (p:ZMod 1) 1,map_one]⟩

theorem trivial_average (ha : Forms a b) :
    finiteMean a b 1 1 (fun _ => 1) (fun _ _ => 1) = 1 := by
  apply tendsto_nhds_unique (finiteMean_limit ha one_pos one_pos (Weight.unit 1)
    (fun _ => one_based 1))
  simp [blockAverage,cycle,capPeriod,periodicProduct,onForm,capWeight,periodicLift]

theorem packet_residue (ha : Forms a b) (hs : ∀ p ∈ S, p.Prime)
    (hz : ∀ j, ∀ p ∈ S, ‖Z j p‖ = 1) :
    ResidueMean a b (fun _ => 1) (fun j => packet S (Z j))
      (∏ p ∈ S, primeMean a b p Z) := by
  have he := finiteMean_packet ha one_pos one_pos (Weight.unit 1)
    (fun _ => one_based 1) (fun p hp => ⟨hs p hp,by simp [(hs p hp).ne_one]⟩) hz
  have hh := finiteMean_residue ha one_pos (modulus_pos one_pos hs) (Weight.unit 1)
    (fun j => extend_packet (one_based 1) (hz j))
  rw [he,trivial_average ha,one_mul] at hh
  simpa only [one_mul] using hh

def roughWave (y t : ℝ) := positivePart (fun n => arch t (rough y n))

def smoothPacket (y t : ℝ) := packet (primes y) (arch (-t))

def waveProduct (a : Fin k → ℕ) (b : Fin k → ℤ) (y : ℝ) (t : Fin k → ℝ) :=
  ∏ p ∈ primes y, primeMean a b p (fun i => arch (-t i))

theorem arch_neg (t : ℝ) (n : ℕ) : arch (-t) n = conj (arch t n) := by
  simp only [arch,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    neg_mul,Complex.ofReal_neg,mul_neg]

theorem roughWave_bound (y t : ℝ) (n : ℕ) : ‖roughWave y t n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with h|h
  · simp [roughWave,positivePart,h]
  rw [roughWave,positivePart,ite_eq_right h.ne',(arch_phase t).2 _ (parts_pos _ h).2]

theorem smoothPacket_phase (y t : ℝ) : Phase (smoothPacket y t) :=
  packet_phase fun _ hp => (arch_phase _).2 _ (mem_filter.mp hp).2.pos

theorem smoothPacket_eq (hy : 0 ≤ y) (t : ℝ) (hn : 0 < n) :
    smoothPacket y t n = arch (-t) (smooth y n) := by
  apply (smoothPacket_phase y t).1.agree (low_phase y (arch_phase (-t))).1 hn
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1
  rw [smoothPacket,packet_prime _ _ h,low_prime (arch_phase _) _ h]
  simp only [primes_mem hy,h,true_and]

theorem roughWave_factor (hy : 0 ≤ y) (t : ℝ) (hn : 0 < n) :
    roughWave y t n = smoothPacket y t n * arch t n := by
  obtain ⟨hu,hv⟩ := parts_pos y hn
  have h := (arch_phase t).1.2.2 _ _ hu hv
  rw [parts_mul _ hn] at h
  rw [roughWave,positivePart,ite_eq_right hn.ne',smoothPacket_eq hy _ hn,arch_neg,h,
    ← mul_assoc,mul_comm (conj _),(arch_phase t).cancel hu,one_mul]

theorem smoothPacket_match (hy : 0 ≤ y) (hyz : y ≤ z) (t : ℝ) :
    MatchesAbove (1:DirichletCharacter ℂ 1) (smoothPacket y t) z := by
  have hf := smoothPacket_phase y t
  refine ⟨hf.1.disk,fun p hp he l => ?_⟩
  have hn : p ∉ primes y := fun h => he.not_ge (((primes_mem hy).mp h).2.trans hyz)
  rw [hf.1.pow hp.pos,smoothPacket,packet_prime _ _ hp,ite_eq_right hn,one_pow,
    Subsingleton.elim ((↑(p^l : ℕ)):ZMod 1) 1,map_one]

theorem waveProduct_residue (ha : Forms a b) (y : ℝ) (t : Fin k → ℝ) :
    ResidueMean a b (fun _ => 1) (fun j => smoothPacket y (t j)) (waveProduct a b y t) :=
  packet_residue ha (fun _ hp => (mem_filter.mp hp).2)
    (fun _ _ hp => (arch_phase _).2 _ (mem_filter.mp hp).2.pos)

theorem waveProduct_bound (ha : Forms a b) (y : ℝ) (t : Fin k → ℝ) :
    ‖waveProduct a b y t‖ ≤ 1 := by
  rw [waveProduct,norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ hp =>
    finiteMean_bound ha one_pos (mem_filter.mp hp).2.pos (Weight.unit 1)
      (fun _ => valuation_based _ ((arch_phase _).2 _ (mem_filter.mp hp).2.pos))

end
end AffineElliott
end
