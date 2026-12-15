module

public import AffineElliott.Carrier

/-! # The scalar projections satisfy the input of the sampling theorem -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
open Chowla.Projection (moment projected_moment read_unit)

variable {X : ℕ → ℝ} {s : ℕ → Signal} {z : ℕ → ℕ → ℂ}

/-- A real projection, viewed as complex-valued for the sampling step. -/
def projected (s : ℕ → Signal) (z : ℕ → ℕ → ℂ) (i n : ℕ) : ℂ :=
  Chowla.Projection.read (s i) (z i) n

theorem Carrier.projected_bound (hz : Carrier X s z) (i n : ℕ) :
    ‖projected s z i n‖ ≤ 1 := by
  rw [projected,Complex.norm_real,Real.norm_eq_abs]
  exact read_unit (s i) (hz.unit i) n

theorem Carrier.projected_fixed (hz : Carrier X s z) (hs : ArrayLimit X s) :
    FixedDilations (projected s z) (fun _ d => (Chowla.L d:ℂ)) := by
  intro d hd
  filter_upwards [hz.dilates hs d hd] with i hi
  refine ⟨by rw [Complex.norm_real,Real.norm_eq_abs,Chowla.Law.abs_L_eq hd],fun n _ => ?_⟩
  rw [projected,projected,hi,Complex.ofReal_mul]

theorem projected_sum (s : ℕ → Signal) (z : ℕ → ℕ → ℂ) (i N P a : ℕ)
    (J C : Finset ℕ) :
    (∑ x ∈ Ioc 0 N with x % P = a, mixedTerm (projected s z i) J C x) =
      ((∑ x ∈ Ioc 0 N, (if x % P = a then (1:ℝ) else 0) *
        ∏ j ∈ J, Chowla.Projection.read (s i) (z i) (x+j):ℝ):ℂ) := by
  rw [sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [mixedTerm,projected,Complex.conj_ofReal,ite_self,Complex.ofReal_mul,
    Complex.ofReal_prod]
  split <;> simp

/-- Orthogonality on the real row gives all prefix moments even with
arbitrary independent conjugations, since its values are real. -/
theorem Carrier.projected_moments (hz : Carrier X s z) (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf) :
    PrefixMoments X (projected s z) := by
  intro J hJ C P hP a _ t ht ε he
  let g : ℕ → ℝ := fun n => if n % P = a then 1 else 0
  have hg : ∀ n, |g n| ≤ 1 := by intro n; unfold g; split <;> simp
  have hp : ∀ n j, g (n+j*P) = g n := by intro n j; simp [g,Nat.add_mul_mod_self_right]
  have h := projected_moment hGRH hs hz.unit hz.slow (hz.dilates hs) ht hJ hg hP hp
  have he' : 0 < ε/t := div_pos he ht
  have ht' := hs.large.const_mul_atTop ht
  filter_upwards [Metric.tendsto_nhds.mp h _ he',ht'.eventually_ge_atTop 1] with i hi hX
  change 1 ≤ t * X i at hX
  have hn : 0 < ⌊t * X i⌋₊ := Nat.floor_pos.mpr hX
  dsimp only [Chowla.Projection.moment] at hi
  rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,
    div_lt_iff₀ (by positivity : 0 < (⌊t * X i⌋₊:ℝ))] at hi
  rw [projected_sum,Complex.norm_real,Real.norm_eq_abs]
  refine hi.le.trans ((mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) he'.le).trans_eq ?_)
  field_simp

end
end AffineElliott
end
