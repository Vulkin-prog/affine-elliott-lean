module

public import AffineElliott.LocalMass
public import Mathlib.Algebra.Polynomial.Taylor
public import OAI.Combinatorics.Progressions.Geometry.FiniteSupportCutoffTransfer

/-! # Polynomial twists and exact cancellation on supported integer cubes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3

/-- The e(x) convention, with real arguments measured in turns. -/
def turn (x : ℝ) := Complex.exp ((x:ℂ)*(2*Real.pi*Complex.I))

theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 := by
  simpa [turn, mul_assoc] using Complex.norm_exp_ofReal_mul_I (x*(2*Real.pi))

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_int (n : ℤ) : turn n = 1 := by
  simp [turn]

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  rw [turn,turn,turn,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem turn_neg (x : ℝ) : turn (-x) = conj (turn x) := by
  rw [turn,turn,← Complex.exp_conj,map_mul,Complex.conj_ofReal,map_mul,Complex.conj_I,
    map_mul,map_ofNat,Complex.conj_ofReal,Complex.ofReal_neg]
  ring_nf

theorem turn_sub (x y : ℝ) : turn (x-y) = turn x * conj (turn y) := by
  rw [sub_eq_add_neg,turn_add,turn_neg]

def polyTwist (f : ℕ → ℂ) (p : Polynomial ℝ) (n : ℕ) := f n * turn (p.eval n)

def polyStep (h : ℝ) (p : Polynomial ℝ) := Polynomial.taylor h p - p

theorem polyStep_eval (h : ℝ) (p : Polynomial ℝ) (x : ℝ) :
    (polyStep h p).eval x = p.eval (x+h) - p.eval x := by
  rw [polyStep,Polynomial.eval_sub,Polynomial.taylor_eval]

theorem polyStep_high {p : Polynomial ℝ} {d : ℕ} (hp : p.natDegree ≤ d) (h : ℝ) :
    (polyStep h p).coeff d = 0 := by
  rw [polyStep,Polynomial.coeff_sub]
  rcases hp.eq_or_lt with rfl|hl
  · rw [Polynomial.coeff_taylor_natDegree,Polynomial.coeff_natDegree,sub_self]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hl :
    (Polynomial.taylor h p).natDegree < d), Polynomial.coeff_eq_zero_of_natDegree_lt hl, sub_self]

theorem polyStep_degree {p : Polynomial ℝ} {d : ℕ} (hp : p.natDegree ≤ d+1) (h : ℝ) :
    (polyStep h p).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact polyStep_high (hp.trans hi) _

theorem polyStep_const {p : Polynomial ℝ} (hp : p.natDegree ≤ 0) (h : ℝ) :
    polyStep h p = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),polyStep,
    Polynomial.taylor_C,sub_self]

theorem polyTwist_bound {f : ℕ → ℂ} {L : ℝ} (hf : ∀ n, ‖f n‖ ≤ L)
    (p : Polynomial ℝ) (n : ℕ) : ‖polyTwist f p n‖ ≤ L := by
  rw [polyTwist,norm_mul,turn_norm,mul_one]
  exact hf _

def polyOnInt (a : ℝ) (f : ℤ → ℂ) (p : Polynomial ℝ) (z : ℤ) :=
  f z * turn (p.eval (a+z))

theorem polyOnInt_cross (a : ℝ) (f : ℤ → ℂ) (p : Polynomial ℝ) (h : ℤ) :
    crossDerivative (polyOnInt a f p) (polyOnInt a f p) h =
      polyOnInt a (crossDerivative f f h) (-polyStep h p) := by
  funext n
  simp only [crossDerivative,polyOnInt,← starRingEnd_apply,map_mul,Int.cast_add,
    ← add_assoc a,Polynomial.eval_neg,polyStep_eval,neg_sub,turn_sub]
  ring

theorem supportedCube_poly (d : ℕ) (J : Finset ℤ) (a : ℝ) (f : ℤ → ℂ)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) :
    supportedCubeSum (d+1) (J : Set ℤ) (fun _ => polyOnInt a f p) =
      supportedCubeSum (d+1) (J : Set ℤ) (fun _ => f) := by
  induction d generalizing J f p with
  | zero =>
    rw [supportedCubeSum_derivative,supportedCubeSum_derivative]
    have he (h : ℤ) : crossDerivative (polyOnInt a f p) (polyOnInt a f p) h =
        crossDerivative f f h := by
      rw [polyOnInt_cross,polyStep_const hp,neg_zero]
      funext x
      rw [polyOnInt,Polynomial.eval_zero,turn_zero,mul_one]
    simp only [he]
  | succ d ih =>
    rw [supportedCubeSum_derivative,supportedCubeSum_derivative]
    apply sum_congr rfl
    intro h _
    simp only [polyOnInt_cross]
    exact ih _ _ _ (by rw [Polynomial.natDegree_neg]; exact polyStep_degree hp _)

theorem blockGowers_poly {d : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ d)
    (f : ℕ → ℂ) (a m : ℕ) :
    blockGowers (d+1) (polyTwist f p) a m = blockGowers (d+1) f a m := by
  let g := fun z : ℤ => f (a+z.toNat)
  rw [blockGowers,blockGowers]
  refine (finiteSupportGowersNorm_congr_on _ _ _ (polyOnInt a g p) ?_).trans ?_
  · intro z hz
    have h := (mem_Ico.mp hz).1
    have e : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg h
    simp only [polyTwist,polyOnInt,g,Nat.cast_add,e]
  · rw [finiteSupportGowersNorm,finiteSupportGowersNorm,supportedCube_poly _ _ _ _ _ hp]

end
end AffineElliott
end
