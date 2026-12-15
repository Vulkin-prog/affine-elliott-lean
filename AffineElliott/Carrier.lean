module

public import AffineElliott.Outer
public import Chowla.Projection.Prefix

/-! # An exact, slowly varying change to the real sign action -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal signalAt)
open Chowla.Ladder (Spot arrays)
open Chowla.Projection (Dilates read)

variable {X : ℕ → ℝ} {s : ℕ → Signal} {z : ℕ → ℕ → ℂ}

/-- The signal and the scale converge together through all the finite tests. -/
def ArrayLimit (X : ℕ → ℝ) (s : ℕ → Signal) :=
  Tendsto (fun i => (⟨s i,X i⟩ : Spot)) atTop arrays

theorem ArrayLimit.large (hs : ArrayLimit X s) : Tendsto X atTop atTop :=
  Chowla.Ladder.base_large.comp hs

theorem ArrayLimit.mirror (hs : ArrayLimit X s) :
    ArrayLimit X (fun i => Chowla.mirror (s i)) :=
  Chowla.Ladder.mirror_tendsto hs

theorem ArrayLimit.prime (hs : ArrayLimit X s) {p : ℕ} (hp : p.Prime) :
    ∀ᶠ i in atTop, ∀ n, @signalAt (s i) (p*n) = (s i).phase p * @signalAt (s i) n := by
  filter_upwards [hs.eventually (Chowla.Ladder.tests_eventually 1),
    (Chowla.Ladder.R_tendsto.comp hs.large).eventually_ge_atTop (log p)] with i h hr
  let _ : Signal := s i
  exact h.acts p hp (by simpa using hr)

theorem ArrayLimit.fixed (hs : ArrayLimit X s) :
    ∃ ω, FixedDilations (fun i => (s i).value) ω := by
  apply fixed_action_of_primes
  intro p hp
  refine ⟨fun i => (s i).phase p,?_⟩
  filter_upwards [hs.prime hp] with i hi
  refine ⟨@Signal.unit (s i) p,fun n hn => ?_⟩
  simpa only [signalAt,ite_eq_right hn.ne',ite_eq_right (Nat.mul_pos hp.pos hn).ne'] using hi n

/-- A unit multiplier with exact eventual prime action and small mean
variation under each fixed translation. -/
structure Carrier (X : ℕ → ℝ) (s : ℕ → Signal) (z : ℕ → ℕ → ℂ) : Prop where
  unit : ∀ i n, ‖z i n‖ = 1
  prime : ∀ p : ℕ, p.Prime → ∀ᶠ i in atTop, ∀ n, 0 < n →
    z i (p*n) = ((Chowla.L p:ℂ) / (s i).phase p) * z i n
  slow : Chowla.Tuning.Slow X z

theorem phase_unit (σ : Signal) {p : ℕ} (hp : p.Prime) :
    ‖(Chowla.L p:ℂ) / σ.phase p‖ = 1 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,Chowla.Law.abs_L_eq hp.pos,
    @Signal.unit σ p,div_one]

theorem ArrayLimit.carrier (hs : ArrayLimit X s) : ∃ z, Carrier X s z := by
  obtain ⟨w,hw,hp,hv⟩ := Chowla.Tuning.slow_solution hs.large
    (fun i p => (Chowla.L p:ℂ) / (s i).phase p) (fun i _ => phase_unit (s i))
  exact ⟨w,hw,hp,hv⟩

theorem Carrier.fixed (h : Carrier X s z) : ∃ ψ, FixedDilations z ψ := by
  apply fixed_action_of_primes
  intro p hp
  refine ⟨fun i => (Chowla.L p:ℂ) / (s i).phase p,?_⟩
  filter_upwards [h.prime p hp] with i hi
  exact ⟨phase_unit _ hp,hi⟩

theorem Carrier.rotate (h : Carrier X s z) {c : ℂ} (hc : ‖c‖ = 1) :
    Carrier X s (fun i n => c * z i n) := by
  refine ⟨fun i n => by rw [norm_mul,hc,h.unit,one_mul],?_,?_⟩
  · intro p hp
    filter_upwards [h.prime p hp] with i hi n hn
    rw [hi n hn,mul_left_comm]
  · intro j B hb ε he
    filter_upwards [h.slow j _ hb _ he] with i hi M hm
    simpa only [← mul_sub,norm_mul,hc,one_mul] using hi M hm

theorem Carrier.read_prime (h : Carrier X s z) (hs : ArrayLimit X s) {p : ℕ} (hp : p.Prime) :
    ∀ᶠ i in atTop, ∀ n, read (s i) (z i) (p*n) = Chowla.L p * read (s i) (z i) n := by
  filter_upwards [h.prime p hp,hs.prime hp] with i hz hi n
  by_cases hn : n = 0
  · simp [hn,Chowla.Projection.read,signalAt]
  have h₀ : (s i).phase p ≠ 0 := norm_ne_zero_iff.mp (by rw [@Signal.unit (s i) p]; simp)
  have e : z i (p*n) * @signalAt (s i) (p*n) =
      (Chowla.L p:ℂ) * (z i n * @signalAt (s i) n) := by
    rw [hz n (Nat.pos_of_ne_zero hn),hi n]
    field_simp
  rw [Chowla.Projection.read,Chowla.Projection.read,e,Complex.re_ofReal_mul]

theorem Carrier.dilates (h : Carrier X s z) (hs : ArrayLimit X s) :
    Dilates (fun i => read (s i) (z i)) := by
  intro d
  induction d using Nat.recOnMul with
  | zero => simp
  | one => simp [Chowla.L,ArithmeticFunction.liouville_apply]
  | prime p hp => exact fun _ => h.read_prime hs hp
  | mul a b ha hb =>
    intro hd
    obtain ⟨ha',hb'⟩ := show 0 < a ∧ 0 < b from by
      constructor <;> by_contra! hz <;> simp [show _ = 0 from Nat.eq_zero_of_le_zero hz] at hd
    filter_upwards [ha ha',hb hb'] with i h₁ h₂ n
    rw [Nat.mul_assoc,h₁,h₂,Chowla.Law.L_mul,mul_assoc]

end
end AffineElliott
end
