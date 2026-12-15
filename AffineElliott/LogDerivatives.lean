module

public import AffineElliott.Jets
public import AffineElliott.ScaledTaylor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # All real derivatives of the logarithmic phase -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {v t : Fin k → ℝ} {x X L U V : ℝ}
  {I : Finset ℕ}

def logMultiplier (d : ℕ) := (-1:ℝ)^d * d.factorial

def logSlope (v t : Fin k → ℝ) (d : ℕ) (x : ℝ) :=
  logMultiplier d * ∑ i, t i / (x+v i)^(d+1)

theorem logMultiplier_ge (d : ℕ) : 1 ≤ |logMultiplier d| := by
  simp only [logMultiplier,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  exact_mod_cast Nat.factorial_pos d

theorem logMultiplier_next (d : ℕ) :
    logMultiplier (d+1) = logMultiplier d * (-(d+1:ℝ)) := by
  rw [logMultiplier,logMultiplier,Nat.factorial_succ,pow_succ]
  push_cast
  ring

theorem logPhase_deriv (ha : Forms a b) (t : Fin k → ℝ)
    (hp : ∀ i, 0 < x + beta a b i) :
    HasDerivAt (logPhase a b t) (logSlope (beta a b) t 0 x) x := by
  simp only [logSlope,logMultiplier,pow_zero,Nat.factorial_zero,Nat.cast_one,
    mul_one,one_mul,zero_add,pow_one]
  apply HasDerivAt.fun_sum
  intro i _
  have h : (0:ℝ) < a i := Nat.cast_pos.mpr (ha.2.1 i)
  have he : a i*x+(b i:ℝ) = a i*(x + beta a b i) := by
    rw [beta,mul_add,mul_div_cancel₀ _ h.ne']
  have hd : HasDerivAt (fun y => (a i:ℝ)*y + b i) (a i:ℝ) x := by
    simpa using (((hasDerivAt_id' x).const_mul (a i:ℝ)).add_const (b i:ℝ))
  have hn : a i*x+(b i:ℝ) ≠ 0 := he.symm ▸ (mul_pos h (hp i)).ne'
  have hh : t i / (x + beta a b i) = t i * (a i / (a i*x+(b i:ℝ))) := by
    rw [he]
    field_simp
  rw [hh]
  exact (hd.log hn).const_mul _

theorem logSlope_deriv (d : ℕ) (t : Fin k → ℝ) (hp : ∀ i, 0 < x+v i) :
    HasDerivAt (logSlope v t d) (logSlope v t (d+1) x) x := by
  rw [logSlope,logMultiplier_next,mul_assoc,mul_sum]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  have h := hp i
  have he := (hasDerivAt_const x (t i)).fun_div
    (((hasDerivAt_id' x).add_const (v i)).fun_pow (d+1)) (pow_ne_zero _ h.ne')
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,zero_mul,zero_sub,mul_one] at he
  convert he using 1
  rw [pow_succ _ (d+1),pow_succ _ d]
  field_simp

theorem scaled_identity (d : ℕ) (v t : Fin k → ℝ) (hx : 0 < x) :
    x^(d+1) * logSlope v t d x = logMultiplier d * scaledKernel v t d x := by
  rw [logSlope,mul_left_comm,scaledKernel,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [invKernel,show 1+v i/x = (x+v i)/x by field_simp,inv_div,div_pow]
  ring

theorem jet_of_derivatives {φ : ℝ → ℝ} (f : ℕ → ℝ → ℝ) (d : ℕ)
    (hf : Differentiates I φ (f 0)) (hg : ∀ i, Differentiates I (f i) (f (i+1)))
    (he : ∀ x, Cells I x → L ≤ |f d x| ∧ |f d x| ≤ U ∧ |f (d+1) x| ≤ V) :
    Jet I φ d L U V := by
  induction d generalizing φ f with
  | zero =>
    rw [Jet]
    exact ⟨_,_,hf,hg 0,fun x h => ⟨(hg 1 x h).continuousAt,he x h⟩⟩
  | succ d ih =>
    rw [Jet]
    exact ⟨_,hf,ih (fun i => f (i+1)) (hg 0) (fun i => hg _) he⟩

theorem logPhase_jet (ha : Forms a b) (hi : InScale X I)
    (hX : 2*shiftRadius (beta a b) ≤ X) (t : Fin k → ℝ) (d : ℕ)
    (he : ∀ x, Cells I x → L ≤ |logSlope (beta a b) t d x| ∧
      |logSlope (beta a b) t d x| ≤ U ∧ |logSlope (beta a b) t (d+1) x| ≤ V) :
    Jet I (logPhase a b t) d L U V := by
  have h₀ : 1 ≤ X := by linarith [shiftRadius_ge (beta a b)]
  have hp (x) (hx : Cells I x) := translate_pos hX (hx.bounds hi h₀).1
  exact jet_of_derivatives (logSlope (beta a b) t) d (fun x h => logPhase_deriv ha t (hp x h))
    (fun i x h => logSlope_deriv _ _ (hp x h)) he

end
end AffineElliott
end
