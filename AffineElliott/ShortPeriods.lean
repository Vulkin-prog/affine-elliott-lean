module

public import AffineElliott.CutScales
public import AffineElliott.PeriodicForms

/-! # A finite family of short periods and its total coefficient bound -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k D M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {q d : Fin k → ℕ}
  {χ : (i : Fin k) → DirichletCharacter ℂ (q i)} {F : Fin k → ℕ → ℂ} {w : ℕ → ℂ}
  {A X η : ℝ}

def cutBox (k D : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Ioc 0 D

def cutPeriod (M : ℕ) (q d : Fin k → ℕ) := M * ∏ i, d i*q i

def cutCoefficient (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ)
    (d : Fin k → ℕ) := ∏ i, charCoeff (χ i) (F i) (d i)

def cutTest (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (w : ℕ → ℂ)
    (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (d : Fin k → ℕ) :=
  periodicProduct (cutPeriod M q d) a b w (fun i => quotientTest (χ i) (d i))

def cutMean (a : Fin k → ℕ) (b : Fin k → ℤ) (M : ℕ) (w : ℕ → ℂ)
    (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ) (D : ℕ) :=
  ∑ d ∈ cutBox k D, cutCoefficient χ F d * cycle (cutPeriod M q d) (cutTest a b M w χ d)

theorem mem_cutBox (hd : d ∈ cutBox k D) (i : Fin k) : 0 < d i ∧ d i ≤ D :=
  mem_Ioc.mp (Fintype.mem_piFinset.mp hd i)

theorem cutPeriod_pos (hM : 0 < M) (hq : ∀ i, 0 < q i) (hd : d ∈ cutBox k D) :
    0 < cutPeriod M q d :=
  Nat.mul_pos hM (prod_pos fun i _ => Nat.mul_pos (mem_cutBox hd i).1 (hq i))

theorem cutPeriod_dvd (M : ℕ) (q d : Fin k → ℕ) (j : Fin k) : d j*q j ∣ cutPeriod M q d :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ j)) _

theorem cutTest_weight (a : Fin k → ℕ) (b : Fin k → ℤ) (hw : Weight M w)
    (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (hd : d ∈ cutBox k D) :
    Weight (cutPeriod M q d) (cutTest a b M w χ d) :=
  product_disk (hw.enlarge (dvd_mul_right _ _))
    (fun i => (quotient_weight (χ i) (mem_cutBox hd i).1).enlarge (cutPeriod_dvd _ _ _ i)) _ _

theorem cutTest_value (hM : 0 < M) (hq : ∀ i, 0 < q i)
    (w : ℕ → ℂ) (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (hd : d ∈ cutBox k D)
    {n : ℕ} (hn : ∀ i, 0 < lin (a i) (b i) n) :
    cutTest a b M w χ d n = w n * ∏ i, quotientTest (χ i) (d i) (lin (a i) (b i) n) :=
  periodicProduct_eq (cutPeriod_pos hM hq hd)
    (fun i => ((quotient_weight (χ i) (mem_cutBox hd i).1).enlarge (cutPeriod_dvd M q d i)).1)
    _ hn

theorem cut_mass (χ : (i : Fin k) → DirichletCharacter ℂ (q i))
    (hf : ∀ i, MultiplicativeDisk (F i)) (D : ℕ) :
    ∑ d ∈ cutBox k D, ‖cutCoefficient χ F d‖ ≤ (D:ℝ)^(2*k) := by
  simp only [cutBox,cutCoefficient,norm_prod]
  rw [sum_prod_piFinset _ (fun i d => ‖charCoeff (χ i) (F i) d‖)]
  have h := prod_le_prod₀ (s:=univ) (fun i _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun i _ => coeff_mass (χ i) (hf i) D)
  simpa [pow_mul] using h

theorem cut_expand (hM : 0 < M) (hq : ∀ i, 0 < q i)
    (w v : ℕ → ℂ) (χ : (i : Fin k) → DirichletCharacter ℂ (q i)) (F : Fin k → ℕ → ℂ)
    (D : ℕ) {I : Finset ℕ} (hn : ∀ n ∈ I, ∀ i, 0 < lin (a i) (b i) n) :
    joint a b (fun i => charCut (χ i) D (F i)) (fun n => w n * v n) I =
      ∑ d ∈ cutBox k D, cutCoefficient χ F d * ∑ n ∈ I, cutTest a b M w χ d n * v n := by
  simp only [joint,charCut,mul_sum]
  rw [sum_comm (s:=cutBox k D)]
  refine sum_congr rfl fun n h => ?_
  rw [prod_univ_sum (κ:=fun _ : Fin k => ℕ) (fun _ => Ioc 0 D)
      (fun i d => charCoeff (χ i) (F i) d * quotientTest (χ i) d (lin (a i) (b i) n)),mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [cutTest_value hM hq w χ (D:=D) hd (hn _ h),prod_mul_distrib,cutCoefficient]
  ring

/-- One exponent budget controls both the total mass and every period. -/
theorem period_budget (k M : ℕ) (A : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, (divCutoff X:ℝ)^(2*k) ≤ X^η ∧
      ∀ q : Fin k → ℕ, (∀ i, (q i:ℝ) ≤ (log X)^A) →
        ∀ d ∈ cutBox k (divCutoff X), (cutPeriod M q d:ℝ) ≤ X^η := by
  let u := η/(1+2*k)
  have hu : 0 < u := by unfold u; positivity
  filter_upwards [divCutoff_small hu,polylog_small A hu,
    (tendsto_rpow_atTop hu).eventually_ge_atTop M,eventually_ge_atTop 1] with X hd hq hM hx
  have hx₀ := zero_lt_one.trans_le hx
  have he : X^u * ((X^u)^2)^k = X^η := by
    rw [← pow_mul,← rpow_mul_natCast hx₀.le,← rpow_add hx₀]
    congr 1
    push_cast
    unfold u
    field_simp
  constructor
  · rw [← he,← pow_mul]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hd _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow hx hu.le))
  intro q hq' d he'
  rw [cutPeriod,Nat.cast_mul,Nat.cast_prod,← he]
  apply mul_le_mul hM _ (by positivity) (by positivity)
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (g:=fun _ => (X^u)^2) ?_).trans_eq (by simp)
  intro i _
  rw [Nat.cast_mul,sq]
  exact mul_le_mul ((Nat.cast_le.mpr (mem_cutBox he' i).2).trans hd) ((hq' i).trans hq)
    (by positivity) (by positivity)

end
end AffineElliott
end
