module

public import AffineElliott.MetricHeights

/-! # A polynomial Lipschitz bound for quotient reconstruction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open OAI.Erdos3
variable {p : ℝ} {a b c d h k n r : ℕ}

open Module
variable {m l u t : ℕ}

open scoped NNReal
variable {s : ℕ}

def lipDegree (d a : ℕ) := (d+d+1) + (1+max (solveDegree d a) 1)

def reconDegree (s d a : ℕ) := 2 + metricDegree s d a + lipDegree d a + (d+1)

theorem Height.coordinateLip (hh : Height p a h) (hp : 1 ≤ p) (hn : n ≤ d) :
    (coordinateLipschitzBound d n (rationalSolveHeight n h) : ℝ)
      ≤ exp ((lipDegree d a:ℝ)*p) := by
  have ht : d+n+1 ≤ d+d+1 := by omega
  have hb := (Height.bound hp ht).mul
    ((hh.solve hp hn).add (Height.bound hp (le_refl 1)) hp)
  simpa [coordinateLipschitzBound,Height,lipDegree] using hb

/-- All five exponential factors are controlled at linear logarithmic cost. -/
theorem recon_lip (s d : ℕ) {ℓ B : ℝ≥0} (hp : 1 ≤ p) (hn : n ≤ d)
    (hh : Height p a h) (hℓ : (ℓ:ℝ) ≤ exp p) (hB : (B:ℝ) ≤ exp p) :
    (rationalReconstructionLipschitzBound s d n h ℓ B : ℝ) ≤
      exp (5*((reconDegree s d a:ℝ)*p)) := by
  let q := (reconDegree s d a:ℝ)*p
  have hp' := zero_le_one.trans hp
  have hq (k : ℕ) (hk : k ≤ reconDegree s d a) :
      exp ((k:ℝ)*p) ≤ exp q :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hp')
  have hpe : exp p ≤ exp q := by simpa using hq 1 (by unfold reconDegree;omega)
  have hq1 := hp.trans (exp_le_exp.mp hpe)
  have htwo : 2 ≤ exp q := by linarith [Real.add_one_le_exp q]
  let C := bchLogMetricConstant s n h 1
  have hC : (C:ℝ) ≤ exp q :=
    (hh.logMetric hp hn s).trans (hq _ (by unfold reconDegree;omega))
  let A := coordinateLipschitzBound d n (rationalSolveHeight n h)
  have hA : (A:ℝ) ≤ exp q :=
    (hh.coordinateLip hp hn).trans (hq _ (by unfold reconDegree;omega))
  have hdim : (n:ℝ)+1 ≤ exp q := by
    simpa using le_trans (Height.bound hp (Nat.succ_le_succ hn) :
      ((n+1:ℕ):ℝ) ≤ exp (((d+1:ℕ):ℝ)*p)) (hq _ (by unfold reconDegree;omega))
  have hfirst : (ℓ : ℝ) * (2 * ((A : ℝ) * ((n : ℝ) + 1) * C)) ≤ Real.exp (5 * q) := by
    calc
      _ ≤ Real.exp q * (Real.exp q * (Real.exp q * Real.exp q * Real.exp q)) := by
        gcongr
        · exact hℓ.trans hpe
      _ = Real.exp (5 * q) := by simp only [← Real.exp_add]; congr 1; ring
  have hsecond : 2 * (B : ℝ) / ((C : ℝ)⁻¹ / 2) ≤ Real.exp (5 * q) := by
    calc
      _ = 2 * 2 * (B : ℝ) * C := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
      _ ≤ Real.exp q * Real.exp q * Real.exp q * Real.exp q := by gcongr; exact hB.trans hpe
      _ = Real.exp (4 * q) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (5 * q) := Real.exp_le_exp.mpr (by linarith)
  have hmax : (rationalReconstructionLipschitzBound s d n h ℓ B : ℝ) ≤ Real.exp (5 * q) := by
    change max ((ℓ : ℝ) * (2 * ((A : ℝ) * ((n : ℝ) + 1) * C)))
      (2 * (B : ℝ) / ((C : ℝ)⁻¹ / 2)) ≤ _
    exact max_le hfirst hsecond
  exact hmax

end LastBlock

end
end AffineElliott
end
