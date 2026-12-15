module

public import AffineElliott.TameLog
public import AffineElliott.WeylInverse

/-! # Polynomial tests on blocks, unit intervals and complete residues -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Polynomial

/-- Real tests, with no coefficient bound. -/
structure RealTest (d : ℕ) where
  poly : Polynomial ℝ
  degree : poly.natDegree ≤ d

instance (d : ℕ) : Inhabited (RealTest d) := ⟨0,by simp⟩

/-- Integer numerators over a common denominator. The optional integral
change of origin simplifies the passage between different blocks. -/
structure RationalTest (d : ℕ) where
  q : ℕ
  pos : 0 < q
  z : ℕ → ℤ
  shift : ℕ

instance (d : ℕ) : Inhabited (RationalTest d) := ⟨1,by decide,fun _ => 0,0⟩

variable {d q m u : ℕ} {f g U : ℕ → ℂ} {F : ℝ → ℂ}

def RationalTest.real (R : RationalTest d) : RealTest d where
  poly := ∑ j ∈ range (d+1), C ((R.z j:ℝ)/R.q) * (X+C (R.shift:ℝ))^j
  degree := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
    exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem RationalTest.eval (R : RationalTest d) (x : ℝ) :
    R.real.poly.eval x = ∑ j ∈ range (d+1), (R.z j:ℝ)/R.q * (x+R.shift)^j := by
  simp [real,eval_finsetSum]

theorem turn_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    turn (∑ i ∈ s, a i) = ∏ i ∈ s, turn (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [turn_zero]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,turn_add,ih]

theorem RationalTest.period (R : RationalTest d) :
    Function.Periodic (fun n : ℕ => turn (R.real.poly.eval (n:ℝ))) R.q := by
  intro n
  simp only [R.eval,turn_sum]
  refine prod_congr rfl fun j _ => ?_
  have h := (rational_period j R.pos (R.z j)).1 (n+R.shift)
  rw [Nat.add_right_comm] at h
  simpa only [powerTwist,Nat.cast_add] using h

def RationalTest.row (R : RationalTest d) (U : ℕ → ℂ) := polyTwist U R.real.poly

theorem RationalTest.weight (R : RationalTest d) (hu : Weight q U) :
    Weight (q*R.q) (R.row U) :=
  ⟨(periodic_enlarge hu.1 (dvd_mul_right _ _)).mul
    (periodic_enlarge R.period (dvd_mul_left _ _)),polyTwist_bound hu.2 _⟩

def RationalTest.avg (R : RationalTest d) (q : ℕ) (U : ℕ → ℂ) :=
  cycle (q*R.q) (R.row U)

def residueMax (d q : ℕ) (U : ℕ → ℂ) := ⨆ R : RationalTest d, ‖R.avg q U‖

theorem residueMax_nonneg (d q : ℕ) (U : ℕ → ℂ) : 0 ≤ residueMax d q U :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem average_norm_le (hq : 0 < q) (hu : Weight q U) (R : RationalTest d) :
    ‖R.avg q U‖ ≤ 1 := cycle_norm (Nat.mul_pos hq R.pos) (R.weight hu).2

theorem residueMax_le (hq : 0 < q) (hu : Weight q U) (d : ℕ) :
    residueMax d q U ≤ 1 := ciSup_le (average_norm_le hq hu)

theorem le_residueMax (hq : 0 < q) (hu : Weight q U) (R : RationalTest d) :
    ‖R.avg q U‖ ≤ residueMax d q U :=
  le_ciSup (show BddAbove (Set.range fun S : RationalTest d => ‖S.avg q U‖) from
    ⟨1,by rintro _ ⟨S,rfl⟩; exact average_norm_le hq hu S⟩) R

theorem residueMax_scale (c : ℂ) (d q : ℕ) (U : ℕ → ℂ) :
    residueMax d q (fun n => c * U n) = ‖c‖ * residueMax d q U := by
  rw [residueMax,residueMax,Real.mul_iSup_of_nonneg (norm_nonneg c)]
  congr 1
  ext R
  rw [← norm_mul]
  congr 1
  simp only [RationalTest.avg,RationalTest.row,polyTwist,cycle,mul_assoc]
  rw [← mul_sum,mul_div_assoc]

def blockAvg (f : ℕ → ℂ) (u m : ℕ) := (∑ n ∈ Ico u (u+m), f n)/(m:ℂ)

theorem blockAvg_range (f : ℕ → ℂ) (u m : ℕ) :
    blockAvg f u m = cycle m (fun j => f (u+j)) := by
  rw [blockAvg,cycle,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

def blockMax (d : ℕ) (f : ℕ → ℂ) (u m : ℕ) :=
  ⨆ p : RealTest d, ‖blockAvg (polyTwist f p.poly) u m‖

theorem blockMax_nonneg (d : ℕ) (f : ℕ → ℂ) (u m : ℕ) : 0 ≤ blockMax d f u m :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem block_eval_control (hm : 0 < m) (p : RealTest d) (f : ℕ → ℂ) (u : ℕ) :
    ‖blockAvg (polyTwist f p.poly) u m‖ ≤ 3*blockGowers (d+1) f u m := by
  rw [blockAvg,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact (polyTwist_block u hm p.degree).trans_eq (by ring)

theorem le_blockMax (hm : 0 < m) (p : RealTest d) (f : ℕ → ℂ) (u : ℕ) :
    ‖blockAvg (polyTwist f p.poly) u m‖ ≤ blockMax d f u m :=
  le_ciSup (show BddAbove (Set.range fun t : RealTest d =>
      ‖blockAvg (polyTwist f t.poly) u m‖) from
    ⟨_,by rintro _ ⟨t,rfl⟩; exact block_eval_control hm t f u⟩) p

theorem blockMax_le (hm : 0 < m) (hf : ∀ n, ‖f n‖ ≤ 1) (d u : ℕ) :
    blockMax d f u m ≤ 1 := by
  apply ciSup_le
  intro p
  rw [blockAvg_range]
  exact cycle_norm hm fun j => polyTwist_bound hf _ _

theorem blockMax_control (hm : 0 < m) (d : ℕ) (f : ℕ → ℂ) (u : ℕ) :
    blockMax d f u m ≤ 3*blockGowers (d+1) f u m :=
  ciSup_le fun p => block_eval_control hm p f u

theorem blockAvg_sub (f g : ℕ → ℂ) (u m : ℕ) (p : Polynomial ℝ) :
    blockAvg (polyTwist (fun n => f n - g n) p) u m =
    blockAvg (polyTwist f p) u m - blockAvg (polyTwist g p) u m := by
  simp only [blockAvg,polyTwist,sub_mul,sum_sub_distrib,sub_div]

theorem blockMax_change (hm : 0 < m) (d : ℕ) (f g : ℕ → ℂ) (u : ℕ) :
    |blockMax d f u m - blockMax d g u m| ≤
      3*blockGowers (d+1) (fun n => f n - g n) u m := by
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor
  · apply ciSup_le
    intro p
    apply (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans
    rw [← blockAvg_sub]
    exact add_le_add (block_eval_control hm p _ _) (le_blockMax hm p g u)
  apply ciSup_le
  intro p
  apply (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans
  rw [norm_sub_rev,← blockAvg_sub]
  exact add_le_add (block_eval_control hm p _ _) (le_blockMax hm p f u)

end
end AffineElliott
end
