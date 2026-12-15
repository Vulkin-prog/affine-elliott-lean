module

public import AffineElliott.CubeCoordinates
public import AffineElliott.Cycle

/-! # Exact decomposition of the interval cube sum by complete residue classes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3 MeasureTheory
open scoped BigOperators

variable {s m q : ℕ}

def gridScaled (m : ℕ) (p : CubeCoord s → ℤ) := fun i => (p i:ℝ)/m

theorem grid_corner (m : ℕ) (p : CubeCoord s → ℤ) (ω : Fin s → Bool) :
    corner (gridScaled m p) ω = (↑(corner p ω) : ℝ)/m := by
  simp [gridScaled,corner,cubeShift,add_div,Finset.sum_div,ite_div]

abbrev BlockCube (s m : ℕ) := SupportedCube s (↑(Ico (0:ℤ) m) : Set ℤ)

def cubeCoords (p : BlockCube s m) : CubeCoord s → ℤ
  | none => p.val.2
  | some j => p.val.1 j

theorem cubeCoords_inj : Function.Injective (cubeCoords (s:=s) (m:=m)) := by
  intro p r he
  apply Subtype.ext
  exact Prod.ext (funext fun j => congrFun he (some j)) (congrFun he none)

theorem cubeCoords_mem (p : BlockCube s m) (ω) :
    corner (cubeCoords p) ω ∈ Ico (0:ℤ) m := p.property ω

theorem grid_support (hm : 0 < m) (F : ℝ → ℂ) (p : CubeCoord s → ℤ)
    (hp : realTensor F (gridScaled m p) ≠ 0) : ∃ a : BlockCube s m, cubeCoords a = p := by
  have h (ω) : corner p ω ∈ Ico (0:ℤ) m := by
    have he := realTensor_support hp ω
    have h' : 0 < (m:ℝ) := by positivity
    rw [grid_corner,Set.mem_Ico,le_div_iff₀ h',div_lt_iff₀ h',zero_mul,one_mul] at he
    rw [mem_Ico]
    exact_mod_cast he
  refine ⟨⟨(fun j => p (some j), p none), h⟩,?_⟩
  funext i
  cases i <;> rfl

theorem grid_value (hm : 0 < m) (F : ℝ → ℂ) (p : BlockCube s m) (ω) :
    unitPad F (corner (gridScaled m (cubeCoords p)) ω) =
      F ((corner (cubeCoords p) ω).toNat / (m:ℝ)) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (cubeCoords_mem p ω)
  rw [grid_corner,unitPad,Set.indicator_of_mem]
  · rw [← Int.cast_natCast (R:=ℝ) (corner (cubeCoords p) ω).toNat,Int.toNat_of_nonneg h₁]
  have h' : 0 < (m:ℝ) := by positivity
  rw [Set.mem_Ico,le_div_iff₀ h',div_lt_iff₀ h',zero_mul,one_mul]
  exact_mod_cast And.intro h₁ h₂

def sampledTensor (m : ℕ) (r : CubeCoord s → ZMod q) (F : ℝ → ℂ) (x : CubeCoord s → ℝ) :=
  realTensor F (gridScaled m (residuePoint m r x))

theorem sampledTensor_int [NeZero q] (hm : 0 < m) (r : CubeCoord s → ZMod q) (F : ℝ → ℂ) :
    Integrable (sampledTensor m r F) :=
  residue_integrable hm r cubeCoords_inj (grid_support hm F)

def periodicTensor {q : ℕ} (U : ZMod q → ℂ) (r : CubeCoord s → ZMod q) :=
  cubeTensor fun ω => U (corner r ω)

theorem corner_mod (p : CubeCoord s → ℤ) (ω) :
    corner (fun i => (p i : ZMod q)) ω = (↑(corner p ω) : ZMod q) := by
  simp [corner,cubeShift]

def residueBlock (U : ZMod q → ℂ) (F : ℝ → ℂ) (m : ℕ) (n : ℤ) :=
  U n * F (n.toNat / (m:ℝ))

theorem periodic_quadrature [NeZero q] (hm : 0 < m) (U : ZMod q → ℂ) (F : ℝ → ℂ) (s : ℕ) :
    (∑ r : CubeCoord s → ZMod q,
      periodicTensor U r * ∫ x, sampledTensor m r F x) =
    ((q:ℂ)/m)^(s+1) *
      supportedCubeSum s (↑(Ico (0:ℤ) m)) (fun _ => residueBlock U F m) := by
  let V := fun p : CubeCoord s → ℤ => periodicTensor U (fun i => (p i : ZMod q)) *
    realTensor F (gridScaled m p)
  have h (p) (he : V p ≠ 0) : ∃ a : BlockCube s m, cubeCoords a = p :=
    grid_support hm F p (right_ne_zero_of_mul he)
  have h₁ (r : CubeCoord s → ZMod q) : (∫ x, V (residuePoint m r x)) =
      periodicTensor U r * ∫ x, sampledTensor m r F x := by
    simp only [V,residuePoint,cellPoint_mod,sampledTensor,integral_const_mul]
  have h₂ (a : BlockCube s m) : V (cubeCoords a) =
      mixedCubeProduct (fun _ => residueBlock U F m) a.val.1 a.val.2 := by
    unfold V periodicTensor realTensor
    rw [← tensor_mul]
    simp only [grid_value hm,corner_mod]
    rfl
  have he := residue_quadrature q hm cubeCoords_inj h
  simp only [h₁,h₂,CubeCoord,Fintype.card_option,Fintype.card_fin] at he
  exact he

end
end AffineElliott
end
