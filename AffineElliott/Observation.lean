module

public import AffineElliott.ParityMean
public import AffineElliott.Joint

/-! # Tests of the rough part and the sign of Liouville -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- The second input records the sign. False is +1 and true is -1. -/
structure Observation where
  test : ℕ → Bool → ℂ
  bound : ∀ d, 0 < d → ∀ b, ‖test d b‖ ≤ 1

def signBit (n : ℕ) := decide (liou n = -1)

theorem liou_sign {n : ℕ} (hn : 0 < n) : liou n = 1 ∨ liou n = -1 := by
  rw [liou,ArithmeticFunction.liouville_apply hn.ne']
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with h|h
  · left
    rw [h.neg_one_pow,Int.cast_one]
  right
  rw [h.neg_one_pow,Int.cast_neg,Int.cast_one]

variable (A : Observation) (y : ℝ)

def Observation.value (A : Observation) (y : ℝ) :=
  positivePart (fun n => A.test (rough y n) (signBit n))

/-- The scalar in Theorem 1.4, averaged over the two fair signs and
the initial interval with real upper endpoint X. -/
def Observation.mean (A : Observation) (X y : ℝ) :=
  (∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ b, A.test (rough y n) b) / (((2:ℕ):ℂ) * (X:ℂ))

def Observation.coeff (A : Observation) (e : Bool) (d : ℕ) :=
  if e then (A.test d false - A.test d true)/2 else (A.test d false + A.test d true)/2

theorem Observation.coeff_bound (e : Bool) {d : ℕ} (hd : 0 < d) : ‖A.coeff e d‖ ≤ 1 := by
  have he := (add_le_add (A.bound d hd false) (A.bound d hd true)).trans_eq
    (by norm_num : (1:ℝ)+1=2)
  unfold coeff
  split <;> rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num),one_mul]
  · exact (norm_sub_le _ _).trans he
  exact (norm_add_le _ _).trans he

def Observation.site (A : Observation) (y : ℝ) (e : Bool) : PhaseSite where
  cutoff := y
  f := parityPhase e
  B d := parityPhase e d * A.coeff e d
  phase := parity_phase _
  bounded d hd := by
    rw [norm_mul,(parity_phase e).2 _ hd,one_mul]
    exact A.coeff_bound _ hd

theorem Observation.site_value (e : Bool) {n : ℕ} (hn : 0 < n) :
    (A.site y e).value n = parityPhase e n * A.coeff e (rough y n) := by
  obtain ⟨hu,hv⟩ := parts_pos y hn
  change marked y (parityPhase e) (fun d => parityPhase e d * A.coeff e d) n = _
  rw [marked,positivePart,ite_eq_right hn.ne',← mul_assoc,← (parity_phase e).1.2.2 _ _ hu hv,
    parts_mul _ hn]

theorem Observation.expand (n : ℕ) : A.value y n = ∑ e, (A.site y e).value n := by
  rw [Fintype.sum_bool]
  rcases n.eq_zero_or_pos with hn|hn
  · simp [hn,Observation.value,PhaseSite.value,marked,positivePart]
  rw [A.site_value _ true hn,A.site_value _ false hn,Observation.value,positivePart,ite_eq_right hn.ne']
  rcases liou_sign hn with h|h <;>
    norm_num [signBit,parityPhase,coeff,h] <;> ring

theorem Observation.expand_mean (X : ℝ) : A.mean X y =
    ∑ e, (A.site y e).parityMean e X := by
  rw [Fintype.sum_bool]
  simp only [mean,Fintype.sum_bool,PhaseSite.parityMean,site,parityPhase,coeff,observe,
    Bool.false_eq_true,ite_false,ite_true,one_mul,zero_add,tmean_zero,← sum_div]
  simp only [sum_add_distrib]
  ring

theorem Observation.mean_bound (X : ℝ) : ‖A.mean X y‖ ≤ 1 := by
  rw [A.expand_mean,Fintype.sum_bool]
  simpa [PhaseSite.parityMean] using (A.site y false).parity_bound false X

theorem expand_observations {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (A : Fin k → Observation) (y : Fin k → ℝ) (w : ℕ → ℂ) (I : Finset ℕ) :
    joint a b (fun j => (A j).value (y j)) w I =
    ∑ e : Fin k → Bool, joint a b (fun j => ((A j).site (y j) (e j)).value) w I := by
  unfold joint
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro n _
  simp only [Observation.expand,Fintype.prod_sum,← mul_sum]

theorem expand_means {k : ℕ} (A : Fin k → Observation) (y : Fin k → ℝ) (x : ℝ) :
    (∏ j, (A j).mean x (y j)) =
    ∑ e : Fin k → Bool, ∏ j, ((A j).site (y j) (e j)).parityMean (e j) x := by
  simp only [Observation.expand_mean,Fintype.prod_sum]

end
end AffineElliott
end
