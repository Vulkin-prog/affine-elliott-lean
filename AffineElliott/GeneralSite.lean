module

public import AffineElliott.SmallCap

/-! # Returning from independent signs to general marked functions -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X α : ℝ} {W n : ℕ}

/-- One site with a multiplicative function and a test on the rough cofactor. -/
structure GeneralSite where
  cutoff : ℝ
  f : ℕ → ℂ
  B : ℕ → ℂ
  mult : MultiplicativeDisk f
  bounded : ∀ n, 0 < n → ‖B n‖ ≤ 1

def GeneralSite.admissible (s : GeneralSite) (X α : ℝ) : Prop :=
  exp ((log X)^α) ≤ s.cutoff ∧ s.cutoff ≤ X

def GeneralSite.value (s : GeneralSite) := marked s.cutoff s.f s.B

def GeneralSite.realize (s : GeneralSite) (W : ℕ) (σ : PrimeSigns X) : PhaseSite :=
  ⟨s.cutoff,signedPhase W s.f σ,s.B,signed_phase W s.mult σ,s.bounded⟩

theorem GeneralSite.bound (s : GeneralSite) (n : ℕ) : ‖s.value n‖ ≤ 1 :=
  marked_bound s.mult.2.1 s.bounded _ _

def withCap (W : ℕ) (f : ℕ → ℂ) (F : PrimeSigns X → ℕ → ℂ) (n : ℕ) :=
  smallCap W f n * finiteAvg (fun σ => F σ n)

theorem withCap_disk {f : ℕ → ℂ} {F : PrimeSigns X → ℕ → ℂ} (hf : MultiplicativeDisk f)
    (hF : ∀ σ, ‖F σ n‖ ≤ 1) (W : ℕ) : ‖withCap W f F n‖ ≤ 1 := by
  rw [withCap,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((smallCap_weight W hf).2 _)).trans
    (finiteAvg_bound hF)

theorem GeneralSite.average (s : GeneralSite) (hn : 0 < n) (h : NoLargeSquare W n)
    (hw : (W:ℝ) ≤ s.cutoff) (hy : s.cutoff ≤ X) :
    s.f (smooth W n) * finiteAvg (fun σ : PrimeSigns X => (s.realize W σ).value n) =
      s.value n := by
  simp only [value,realize,PhaseSite.value,marked,positivePart,ite_eq_right hn.ne']
  rw [finiteAvg_mul,← mul_assoc,signed_low_mean s.mult hn hw hy h]

theorem GeneralSite.point_error (s : GeneralSite) (hn : 0 < n)
    (hw : (W:ℝ) ≤ s.cutoff) (hy : s.cutoff ≤ X) :
    ‖s.value n - withCap W s.f (fun σ : PrimeSigns X => (s.realize W σ).value) n‖ ≤
      ‖s.f (smooth W n) - smallCap W s.f n‖ + 2 * squareLoss W n := by
  have hF (σ : PrimeSigns X) := (s.realize W σ).bound n
  rw [squareLoss]
  split
  next h =>
    rw [withCap,← s.average hn h hw hy,← sub_mul,norm_mul,mul_zero,add_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) (finiteAvg_bound hF)
  apply (norm_sub_le _ _).trans
  have he := withCap_disk (F:=fun σ : PrimeSigns X => (s.realize W σ).value)
    (n:=n) s.mult hF W
  linarith [s.bound n,norm_nonneg (s.f (smooth W n) - smallCap W s.f n)]

theorem GeneralSite.total_error (s : GeneralSite) (hW : 0 < W)
    (hw : (W:ℝ) ≤ s.cutoff) (hy : s.cutoff ≤ X) (N : ℕ) :
    ∑ n ∈ Ioc 0 N,
      ‖s.value n - withCap W s.f (fun σ : PrimeSigns X => (s.realize W σ).value) n‖ ≤
        4 * N / (W:ℝ) := by
  apply (sum_le_sum fun n hn => s.point_error (mem_Ioc.mp hn).1 hw hy).trans
  rw [sum_add_distrib,← mul_sum]
  exact (add_le_add (smallCap_total s.mult hW N)
    (mul_le_mul_of_nonneg_left (squareLoss_total hW N) (by norm_num : (0:ℝ) ≤ 2))).trans_eq
      (by ring)

end
end AffineElliott
end
