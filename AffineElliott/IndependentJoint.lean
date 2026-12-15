module

public import AffineElliott.GeneralSite
public import AffineElliott.L1Joint

/-! # Independent averages on affine products and the cost of passing to a larger period -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M W N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : Finset ℕ}
  {w : ℕ → ℂ} {s : Fin k → GeneralSite} {X : ℝ}

def enlargedWeight (a : Fin k → ℕ) (b : Fin k → ℤ) (M W : ℕ) (w : ℕ → ℂ)
    (s : Fin k → GeneralSite) :=
  periodicProduct (M * smallPeriod W) a b w (fun j => smallCap W (s j).f)

theorem enlarged_disk (hw : Weight M w) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (W : ℕ) (s : Fin k → GeneralSite) :
    Weight (M * smallPeriod W) (enlargedWeight a b M W w s) :=
  product_disk (hw.enlarge (dvd_mul_right _ _)) (fun j =>
    (smallCap_weight W (s j).mult).enlarge (dvd_mul_left _ _)) _ _

theorem joint_independent (hM : 0 < M)
    (h : ∀ n ∈ I, ∀ j, 0 < lin (a j) (b j) n)
    (s : Fin k → GeneralSite) (W : ℕ) (w : ℕ → ℂ)
    (F : Fin k → PrimeSigns X → ℕ → ℂ) :
    joint a b (fun j => withCap W (s j).f (F j)) w I =
      finiteAvg (fun σ : Fin k → PrimeSigns X =>
        joint a b (fun j => F j (σ j)) (enlargedWeight a b M W w s) I) := by
  unfold joint
  rw [finiteAvg_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_finiteAvg,finiteAvg_product (fun j σ => F j σ (lin (a j) (b j) n)),
    enlargedWeight,periodicProduct_eq (mul_pos hM (smallPeriod_pos W))
      (fun j => ((smallCap_weight W (s j).mult).enlarge (dvd_mul_left _ M)).1) _ (h n hn)]
  simp only [withCap,prod_mul_distrib,mul_assoc]

theorem joint_to_avg (ha : Forms a b) (hw : Weight M w) (hM : 0 < M)
    (h : ∀ n ∈ I, ∀ j, lin (a j) (b j) n ∈ Ioc 0 N) (s : Fin k → GeneralSite)
    {G : Fin k → ℕ → ℂ} {F : Fin k → PrimeSigns X → ℕ → ℂ}
    (hg : ∀ j n, 0 < n → ‖G j n‖ ≤ 1)
    (hf : ∀ j σ n, 0 < n → ‖F j σ n‖ ≤ 1)
    {R : ℝ} (he : ∀ j, ∑ n ∈ Ioc 0 N,
      ‖G j n - withCap W (s j).f (F j) n‖ ≤ R) :
    ‖joint a b G w I - finiteAvg (fun σ : Fin k → PrimeSigns X =>
      joint a b (fun j => F j (σ j)) (enlargedWeight a b M W w s) I)‖ ≤ k * R := by
  rw [← joint_independent hM (fun n hn j => (mem_Ioc.mp (h n hn j)).1)]
  apply (joint_change ha hw h hg (fun j n hn =>
    withCap_disk (F:=F j) (n:=n) (s j).mult (fun σ => hf j σ n hn) W)).trans
  exact (sum_le_sum (fun j _ => he j)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem joint_single_bound (ha : Forms a b) (hw : Weight M w)
    (h : ∀ n ∈ I, ∀ j, lin (a j) (b j) n ∈ Ioc 0 N)
    (s : Fin k → GeneralSite) (j : Fin k) :
    ‖joint a b (fun i => (s i).value) w I‖ ≤ ∑ n ∈ Ioc 0 N, ‖(s j).value n‖ := by
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (lin_sum_le (u:=fun n => ‖(s j).value n‖) (ha.2.1 j)
    (fun n hn => h n hn j) (fun _ _ => norm_nonneg _))
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul,← prod_erase_mul univ (fun i => (s i).value (lin (a i) (b i) n)) (mem_univ j)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound fun i _ => (s i).bound _)

theorem form_scale_floor (ha : Forms a b) (hx : (formSize a b:ℝ) ≤ X) :
    X ≤ (⌊formSize a b * X⌋₊:ℝ) ∧ (⌊formSize a b * X⌋₊:ℝ) ≤ formSize a b * X := by
  let j : Fin k := ⟨0,ha.1⟩
  have hu : (2:ℝ) ≤ formSize a b := by
    have he := formSize_le a b j
    have hf := ha.2.1 j
    exact_mod_cast (by omega : 2 ≤ formSize a b)
  have hn : 0 ≤ X := by linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hu hn,Nat.lt_floor_add_one (formSize a b*X)],
    Nat.floor_le (by positivity)⟩

end
end AffineElliott
end
