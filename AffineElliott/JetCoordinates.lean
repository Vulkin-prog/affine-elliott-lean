module

public import AffineElliott.SpeedSeries
public import PaperLib.Dynamics.NilfactorGowers.MalcevCoords

/-! # Coordinate formula for the left logarithmic derivative -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace BCHCoordinates
open OAI.Erdos3 Module LieModule
open scoped TensorProduct
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

open QuotientGroup
variable [LieAlgebra ℝ L] {d : ℕ} (e : Basis (Fin d) ℝ L)

def constants (e : Basis (Fin d) ℝ L) (i j k : Fin d) : ℝ :=
  e.repr ⁅e i,e j⁆ k

def Triangular (e : Basis (Fin d) ℝ L) :=
  ∀ i j r : Fin d, r ≤ max i j → constants e i j r = 0

omit [LieAlgebra ℚ L] in
theorem ad_matrix (x y : L) :
    e.equivFun ⁅x,y⁆ = adCoord (constants e) (e.equivFun x) (e.equivFun y) := by
  funext k
  rw [adCoord_def]
  have ha : (e.coord k) ⁅x,y⁆ =
      ∑ i, e.repr x i * (e.coord k) ⁅e i,y⁆ := bracket_components e (e.coord k) x y
  rw [show e.equivFun ⁅x,y⁆ k = (e.coord k) ⁅x,y⁆ from rfl,ha]
  refine sum_congr rfl fun i _ => ?_
  have hb : (e.coord k) ⁅e i,y⁆ =
      ∑ j, e.repr y j * (e.coord k) ⁅e i,e j⁆ := by
    conv_lhs => rw [←e.sum_repr y]
    simp only [lie_sum,map_sum,lie_smul,map_smul,smul_eq_mul]
  rw [hb,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Algebra.algebraMap_self,RingHom.id_apply]
  change e.repr x i * (e.repr y j * constants e i j k) =
    constants e i j k * e.repr x i * e.repr y j
  ring

omit [LieAlgebra ℚ L] in
theorem repeated_coords (x y : L) (k : ℕ) :
    e.equivFun (repeatedRight x k y) =
      ((-1:ℝ)^k) • ((adCoord (constants e) (e.equivFun x))^[k] (e.equivFun y)) := by
  induction k with
  | zero => simp [repeatedRight]
  | succ k ih =>
    change e.equivFun ⁅repeatedRight x k y,x⁆ = _
    rw [←lie_skew (repeatedRight x k y) x,map_neg,ad_matrix,ih,
      Function.iterate_succ_apply',pow_succ]
    funext r
    simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,adCoord_def]
    rw [mul_sum,← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,← Finset.sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring

omit [LieAlgebra ℚ L] in
theorem repeated_end (he : Triangular e) (x y : L) : repeatedRight x d y = 0 := by
  apply e.equivFun.injective
  rw [repeated_coords,iterAdCoord_eq_zero_of_ge_dim he _ _ le_rfl,smul_zero,map_zero]

theorem variation_coords (he : Triangular e) (hs : 2 ≤ s) (hn : lowerCentralSeries ℚ L L s = ⊥)
    (x y : L) (i : Fin d) :
    e.equivFun (variation s x y) i =
      ∑ k ∈ range d, ((-1:ℝ)^k / ((k+1).factorial:ℝ)) *
        ((adCoord (constants e) (e.equivFun x))^[k] (e.equivFun y)) i := by
  have h := speed_expansion e hs hn x y d (e.coord i)
    (fun z => by rw [repeated_end e he,map_zero]) 1
  simp only [speed,one_smul] at h
  change e.coord i (variation s x y) = _
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  change primitive k 1 * e.equivFun (repeatedRight x k y) i = _
  rw [repeated_coords,Pi.smul_apply,smul_eq_mul,primitive,one_pow]
  ring

end BCHCoordinates

end
end AffineElliott
end
