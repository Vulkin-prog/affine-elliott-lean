module

public import AffineElliott.MetricHeights
public import Chowla.Horizontal.Metric

/-! # Bounding BCH products and conjugates for a fixed dimension -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
variable {s d a : ℕ} {p : ℝ}

def bchProductDegree (s d a : ℕ) := metricDegree s d 2 + s*(2*d+1)*a + (1+a)

theorem bch_product_card {ι : Type*} [Fintype ι] (hd : Fintype.card ι ≤ d)
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L]
    [IsScalarTower ℚ ℝ L]
    (e : Basis (ι) ℝ L) (c : ι → ι → ι → ℚ)
    (hs : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) ⌈exp p⌉₊)
    (hn : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hp : 1 ≤ p) (x y : NilpotentLieBCHGroup L s hn)
    (hx : ∀ i, |e.repr x.coord i| ≤ exp ((a:ℝ)*p))
    (hy : ∀ i, |e.repr y.coord i| ≤ exp ((a:ℝ)*p)) (k : ι) :
    |e.repr (x*y).coord k| ≤ exp ((bchProductDegree s d a:ℝ)*p) := by
  let B := exp ((a:ℝ)*p)
  let H := ⌈exp p⌉₊
  have hb : 0 ≤ B := (exp_pos _).le
  have hB : 1 ≤ B := one_le_exp (by positivity)
  have hy' (i) : |e.repr (-y.coord) i| ≤ B := by simpa [B] using hy i
  have hxy (i) : |e.repr x.coord i - e.repr (-y.coord) i| ≤ 2*B := by
    exact (abs_sub ..).trans (by rw [two_mul]; exact add_le_add (hx i) (hy' i))
  have h := lieBCH_sub_coordinates_bound e c hs hc hn x.coord (-y.coord) hB
    (by positivity) hx hy' hxy k
  rw [neg_neg] at h
  rw [coord_mul]
  apply h.trans
  have hbase : bchBoxCoordinateBound s (Fintype.card ι) H 1 ≤ exp ((metricDegree s d 2:ℝ)*p) := by
    have he := (Height.ceil hp).logMetric hp hd s
    exact le_trans (le_add_of_nonneg_right zero_le_one) he
  have hpow : bchBoxCoordinateBound s (Fintype.card ι) H B =
      bchBoxCoordinateBound s (Fintype.card ι) H 1 * B^(s*(2*Fintype.card ι+1)) := by
    simp [bchBoxCoordinateBound]
  have htwo : 2 ≤ exp p := by linarith [Real.add_one_le_exp p]
  rw [hpow]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hbase (pow_nonneg hb _))
    (mul_le_mul_of_nonneg_right htwo hb) (by positivity) (by positivity))
  apply le_trans (b:=exp ((metricDegree s d 2:ℝ)*p) * B^(s*(2*d+1)) * (exp p * B))
  · gcongr
  apply le_of_eq
  unfold bchProductDegree B
  rw [←exp_natCast_mul,←exp_add,←exp_add,←exp_add]
  push_cast
  congr 1
  ring

theorem bch_product {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra ℚ L]
    [IsScalarTower ℚ ℝ L]
    (e : Basis (Fin d) ℝ L) (c : Fin d → Fin d → Fin d → ℚ)
    (hs : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) ⌈exp p⌉₊)
    (hn : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (hp : 1 ≤ p) (x y : NilpotentLieBCHGroup L s hn)
    (hx : ∀ i, |e.repr x.coord i| ≤ exp ((a:ℝ)*p))
    (hy : ∀ i, |e.repr y.coord i| ≤ exp ((a:ℝ)*p)) (k : Fin d) :
    |e.repr (x*y).coord k| ≤ exp ((bchProductDegree s d a:ℝ)*p) := by
  exact bch_product_card (Fintype.card_fin d).le e c hs hc hn hp x y hx hy k

end LastBlock

end
end AffineElliott
end
