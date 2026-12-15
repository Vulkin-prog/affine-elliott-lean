module

public import AffineElliott.TurnDistance
public import AffineElliott.PhaseWindow
public import AffineElliott.PairedJet

/-! # Periodic weights with a slowly varying factor under Weyl differencing -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X Y L K : ℝ} {I : Finset ℕ} {P Q : ℕ} {u v w : ℕ → ℂ}

def SlowOn (I : Finset ℕ) (X L : ℝ) (v : ℕ → ℂ) :=
  (∀ n, ‖v n‖ ≤ 1) ∧ ∀ n ∈ I, ∀ m ∈ I, n ≤ m →
    ‖v m - v n‖ ≤ (L/X)*((m:ℝ)-n)

def WeylWeight (I : Finset ℕ) (X : ℝ) (P : ℕ) (L : ℝ) (u : ℕ → ℂ) :=
  ∃ w v, Weight P w ∧ SlowOn I X L v ∧ u = (fun n => w n * v n)

theorem WeylWeight.bound (hu : WeylWeight I X P L u) (n : ℕ) : ‖u n‖ ≤ 1 := by
  obtain ⟨w,v,hw,hv,rfl⟩ := hu
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans (hv.1 n)

theorem SlowOn.mul (hu : SlowOn I X L u) (hv : SlowOn I X K v) :
    SlowOn I X (L+K) (fun n => u n * v n) := by
  constructor
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu.1 n)).trans (hv.1 n)
  intro n hn m hm h
  apply (norm_sub_le_norm_sub_add_norm_sub _ (u n*v m) _).trans
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,add_div,add_mul]
  exact add_le_add
    ((mul_le_of_le_one_right (norm_nonneg _) (hv.1 m)).trans (hu.2 n hn m hm h))
    ((mul_le_of_le_one_left (norm_nonneg _) (hu.1 n)).trans (hv.2 n hn m hm h))

theorem WeylWeight.mul (hu : WeylWeight I X P L u) (hv : WeylWeight I X Q K v) :
    WeylWeight I X (P*Q) (L+K) (fun n => u n * v n) := by
  obtain ⟨w,f,hw,hf,rfl⟩ := hu
  obtain ⟨z,g,hz,hg,rfl⟩ := hv
  refine ⟨_,_,((hw.enlarge (dvd_mul_right P Q)).mul (hz.enlarge (dvd_mul_left Q P))),
    hf.mul hg,?_⟩
  funext n
  ring

def stepWeight (u : ℕ → ℂ) (h n : ℕ) := u (n+h) * conj (u n)

theorem SlowOn.step (hu : SlowOn I X L u) (h : ℕ) :
    SlowOn (overlap I h) X (L+L) (stepWeight u h) := by
  have h₁ : SlowOn (overlap I h) X L (fun n => u (n+h)) := by
    refine ⟨fun n => hu.1 _,fun n hn m hm hnm => ?_⟩
    simpa only [Nat.cast_add,add_sub_add_right_eq_sub] using
      hu.2 _ (mem_filter.mp hn).2 _ (mem_filter.mp hm).2 (Nat.add_le_add_right hnm _)
  have h₂ : SlowOn (overlap I h) X L (fun n => conj (u n)) := by
    refine ⟨fun n => (Complex.norm_conj _).trans_le (hu.1 n),fun n hn m hm hnm => ?_⟩
    rw [← map_sub,Complex.norm_conj]
    exact hu.2 _ (mem_filter.mp hn).1 _ (mem_filter.mp hm).1 hnm
  exact h₁.mul h₂

theorem WeylWeight.step (hu : WeylWeight I X P L u) (h : ℕ) :
    WeylWeight (overlap I h) X P (L+L) (stepWeight u h) := by
  obtain ⟨w,v,hw,hv,rfl⟩ := hu
  have hh : Weight P (stepWeight w h) := by
    refine Weight.mul ⟨fun n => ?_,fun n => hw.2 (n+h)⟩ hw.conjugate
    dsimp
    rw [add_right_comm,hw.1]
  refine ⟨_,_,hh,hv.step h,?_⟩
  funext n
  simp only [stepWeight,map_mul]
  ring

theorem shiftSum_polyTwist (I : Finset ℕ) (u : ℕ → ℂ) (p : Polynomial ℝ) (h : ℕ) :
    shiftSum I (polyTwist u p) h =
      ∑ n ∈ overlap I h, polyTwist (stepWeight u h) (polyStep h p) n := by
  apply sum_congr rfl
  intro n _
  simp only [polyTwist,stepWeight,polyStep_eval,Nat.cast_add,turn_sub,map_mul]
  ring

theorem SlowOn.log {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} (ha : Forms a b) (hx : 2*shiftRadius (beta a b) ≤ X)
    (hi : InScale X I) {t : Fin k → ℝ} (ht : Resonance (beta a b) t X K) :
    SlowOn I X (slopeCost (beta a b) 0 * (k*K)) (fun n => wave (logPhase a b t) n) := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hh : Differentiates I (logPhase a b t) (logSlope (beta a b) t 0) :=
    fun _ h => logPhase_deriv ha t (translate_pos hx (h.bounds hi h₀).1)
  refine ⟨fun _ => (wave_norm _ _).le,fun n hn m hm hnm =>
    hh.wave_bound hi ?_ (cell_left hn) (cell_left hm) (Nat.cast_le.mpr hnm)⟩
  intro x h
  apply (slope_upper ha.2.2 hx (h.bounds hi h₀).1 t 0).trans
  rw [pow_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ht.total (zero_lt_one.trans_le h₀)) (slopeCost_nonneg _ _)) (zero_le_one.trans h₀)

end
end AffineElliott
end
