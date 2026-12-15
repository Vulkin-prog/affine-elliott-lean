module

public import AffineElliott.RealTests

/-! # A periodic factor and a uniformly Lipschitz factor from the Weyl box -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Polynomial

variable {d q m u : ℕ} {p : RealTest d} {K L : ℝ}

def roundedTest (p : RealTest d) (q : ℕ) (hq : 0 < q) : RationalTest d :=
  ⟨q,hq,fun j => round (q*p.poly.coeff j),0⟩

def TestError (p : RealTest d) (r : RationalTest d) (m : ℕ) : RealTest d :=
  ⟨_,comp_affine_degree ((natDegree_sub_le p.poly r.real.poly).trans
    (max_le p.degree r.real.degree)) m m⟩

theorem rounded_error (p : RealTest d) (hq : 0 < q) (m : ℕ) (x : ℝ) :
    (TestError p (roundedTest p q hq) m).poly.eval x =
      ∑ j ∈ range (d+1), (p.poly.coeff j - (round (q*p.poly.coeff j):ℝ)/q) *
        (m:ℝ)^j * (1+x)^j := by
  rw [TestError,eval_comp,affinePoly_eval,eval_sub,RationalTest.eval,
    eval_eq_sum_range' (show p.poly.natDegree < d+1 from Nat.lt_succ_of_le p.degree),
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [roundedTest,Nat.cast_zero,add_zero,← sub_mul]
  rw [show (m:ℝ)+m*x = m*(1+x) by ring,mul_pow,mul_assoc]

theorem scaled_coeff (hq : 0 < q) (hm : 0 < m)
    (h : RationalBox d q m K p.poly) {j : ℕ} (hj : 0 < j) (hd : j ≤ d) :
    |(p.poly.coeff j - (round (q*p.poly.coeff j):ℝ)/q) * (m:ℝ)^j| ≤ K := by
  have he := h j hj hd
  have e : p.poly.coeff j - (round (q*p.poly.coeff j):ℝ)/q =
      ((q:ℝ)*p.poly.coeff j-round (q*p.poly.coeff j))/q := by field_simp
  rw [abs_mul,e,abs_div,Nat.abs_cast,abs_pow,Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_right
    ((div_le_self (abs_nonneg _) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans he)
    (by positivity : 0 ≤ (m:ℝ)^j)).trans_eq (div_mul_cancel₀ K (by positivity))

def splitCost (d : ℕ) (K : ℝ) :=
  2*Real.pi * ∑ j ∈ range (d+1), K*(j:ℝ)*2^(j-1)

theorem splitCost_nonneg (d : ℕ) (hK : 0 ≤ K) : 0 ≤ splitCost d K := by
  unfold splitCost
  positivity

theorem rounded_lipschitz (hq : 0 < q) (hm : 0 < m) (hK : 0 ≤ K)
    (h : RationalBox d q m K p.poly) :
    UnitLipschitz (splitCost d K)
      (fun x => turn ((TestError p (roundedTest p q hq) m).poly.eval x)) := by
  intro x hx y hy
  apply (turn_diff _ _).trans
  rw [rounded_error,rounded_error,← sum_sub_distrib,splitCost,mul_assoc (2*Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j hj => ?_
  by_cases he : j = 0
  · simp [he]
  rw [← mul_sub,abs_mul]
  have hv (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : |1+z| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hz.1,hz.2]
  have hxy := abs_pow_sub_pow_le (1+x) (1+y) j
  rw [add_sub_add_left_eq_sub] at hxy
  refine (mul_le_mul (scaled_coeff hq hm h (Nat.pos_of_ne_zero he)
    (Nat.le_of_lt_succ (mem_range.mp hj))) hxy (abs_nonneg _) hK).trans ?_
  have hh := pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
    (max_le (hv x hx) (hv y hy)) (j-1)
  calc
    _ ≤ K * (|x-y| * j*2^(j-1)) := by gcongr
    _ = _ := by ring

theorem UnitLipschitz.twist {F : ℝ → ℂ} (hf : UnitAmplitude F) (hL : UnitLipschitz L F)
    {p : Polynomial ℝ} (hp : UnitLipschitz K (fun x => turn (p.eval x))) :
    UnitLipschitz (L+K) (unitTwist F p) := by
  intro x hx y hy
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F y * turn (p.eval x)) _).trans
  rw [unitTwist,unitTwist,← sub_mul,← mul_sub,norm_mul,norm_mul,turn_norm,mul_one,add_mul]
  exact add_le_add (hL x hx y hy)
    ((mul_le_of_le_one_left (norm_nonneg _) (hf.2 y hy)).trans (hp x hx y hy))

/-- Pull a phase based at m back to a block starting at u. -/
def RationalTest.move (R : RationalTest d) (m u : ℕ) : RationalTest d :=
  { R with shift := R.shift + (m + R.q*u - u) }

theorem RationalTest.move_apply (R : RationalTest d) (m u j : ℕ) :
    turn ((R.move m u).real.poly.eval (↑(u+j):ℝ)) = turn (R.real.poly.eval (↑(m+j):ℝ)) := by
  let n := m+R.q*u-u
  have h₁ := Nat.le_mul_of_pos_left u R.pos
  have e : u+j+n = m+j+R.q*u := by unfold n; omega
  have he := periodic_enlarge R.period (dvd_mul_right R.q u) (m+j)
  rw [← e] at he
  refine Eq.trans ?_ he
  rw [RationalTest.eval,RationalTest.eval]
  refine congrArg turn (sum_congr rfl fun i _ => ?_)
  change (R.z i:ℝ)/R.q * ((↑(u+j):ℝ)+↑(R.shift+n))^i =
    (R.z i:ℝ)/R.q * ((↑(u+j+n):ℝ)+↑R.shift)^i
  push_cast
  ring

theorem split_phase (p : RealTest d) (R : RationalTest d) (hm : 0 < m) (u j : ℕ) :
    turn (p.poly.eval (↑(m+j):ℝ)) =
      turn ((R.move m u).real.poly.eval (↑(u+j):ℝ)) *
      turn ((TestError p R m).poly.eval (j/(m:ℝ))) := by
  rw [R.move_apply,TestError,eval_comp,affinePoly_eval,
    mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),eval_sub,Nat.cast_add,← turn_add,add_sub_cancel]

end
end AffineElliott
end
