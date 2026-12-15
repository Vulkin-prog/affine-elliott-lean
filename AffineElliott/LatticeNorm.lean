module

public import AffineElliott.CubeDirections

/-! # Integer cube counts and the intrinsic normalization on convex bodies -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory OAI.Erdos3
variable {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {M s : ℕ} {u : ι → ℤ}
    {X : ℕ → ℝ} {w : ℕ → (ι → ZMod M) → ℂ} {x : ℝ}

/-- Lattice points in the dilated body. The fallback is immaterial for
compact bodies and positive scales. -/
def points (K : Set (ι → ℝ)) (x : ℝ) : Finset (ι → ℤ) :=
  if h : {p | scaled x p ∈ K}.Finite then h.toFinset else ∅

theorem Body.points_finite (h : Body K) (hx : 0 < x) : {p | scaled x p ∈ K}.Finite := by
  obtain ⟨B,hB,hb⟩ := h.bound
  exact (zbox ι ⌊B*x⌋₊).finite_toSet.subset fun p hp => (scaled_bound hx hB).mp (hb _ hp)

theorem Body.mem_points (h : Body K) (hx : 0 < x) {p : ι → ℤ} :
    p ∈ points K x ↔ scaled x p ∈ K := by
  rw [points,dite_eq_left (h.points_finite hx),Set.Finite.mem_toFinset]
  rfl

/-- All norms here count genuine integer cubes in the window. -/
def regionNorm (K : Set (ι → ℝ)) (s : ℕ) (f : (ι → ℤ) → ℂ) (x : ℝ) :=
  finiteSupportGowersNorm s (points K x) f

def mixedMoment (K : Set (ι → ℝ)) (s : ℕ) (x : ℝ)
    (f : Vertex s → (ι → ℤ) → ℂ) :=
  latticeMean x (fun p => if scaled x p ∈ Directions.cubes K s then
    cubeTensor (fun ω => f ω (vertex ω p)) else 0)

def cubeMoment (K : Set (ι → ℝ)) (s : ℕ) (x : ℝ) (f : (ι → ℤ) → ℂ) :=
  mixedMoment K s x (fun _ => f)

def flatten (p : (Fin s → ι → ℤ) × (ι → ℤ)) (j : Axes s ι) :=
  match j.1 with
  | none => p.2 j.2
  | some i => p.1 i j.2

omit [Fintype ι] in
theorem vertex_flatten (p : (Fin s → ι → ℤ) × (ι → ℤ)) (ω : Vertex s) :
    vertex ω (flatten p) = p.2 + cubeShift p.1 ω := by
  funext j
  simp [vertex,flatten,corner,cubeShift,ite_apply]

omit [Fintype ι] in
theorem flat_inj : Function.Injective (flatten (s:=s) (ι:=ι)) := by
  intro p p' he
  exact Prod.ext (funext fun i => funext fun j => congrFun he (some i,j))
    (funext fun j => congrFun he (none,j))

theorem Body.mixed_eq (h : Body K) (hx : 0 < x) (s : ℕ) (f : Vertex s → (ι → ℤ) → ℂ) :
    mixedMoment K s x f =
      supportedCubeSum s (points K x : Set (ι → ℤ)) f / (x:ℂ)^Fintype.card (Axes s ι) := by
  let Q := (points K x : Set (ι → ℤ))
  let e := fun c : SupportedCube s Q => flatten c.val
  have hm (c : (Fin s → ι → ℤ) × (ι → ℤ)) :
      scaled x (flatten c) ∈ Directions.cubes K s ↔ ∀ ω : Vertex s, c.2 + cubeShift c.1 ω ∈ Q := by
    simp only [mem_cubes,vertex_scaled,vertex_flatten,Q,mem_coe,h.mem_points hx]
  let W := fun p : Axes s ι → ℤ => if scaled x p ∈ Directions.cubes K s then
    cubeTensor (fun ω => f ω (vertex ω p)) else 0
  have he : Function.Injective e := flat_inj.comp Subtype.val_injective
  have hs : Function.support W ⊆ ((univ.image e : Finset (Axes s ι → ℤ)) : Set _) := by
    intro p hp
    let c := ((fun i j => p (some i,j)),start p)
    have hc : flatten c = p := by
      funext j
      rcases j with ⟨_|i,j⟩ <;> rfl
    have hh : scaled x p ∈ Directions.cubes K s := by
      by_contra hh
      exact hp (by simp [W,hh])
    exact mem_image.mpr ⟨⟨c,(hm c).mp (hc.symm ▸ hh)⟩,mem_univ _,hc⟩
  change (∑ᶠ p, W p) / _ = _
  rw [finsum_eq_sum_of_support_subset _ hs,sum_image he.injOn]
  congr 1
  unfold supportedCubeSum
  refine sum_congr rfl fun c _ => ?_
  simp only [W,e,ite_eq_left ((hm _).mpr c.property),vertex_flatten,cubeTensor,mixedCubeProduct]

theorem Body.density_eq (h : Body K) (hx : 0 < x) (s : ℕ) :
    density (Directions.cubes K s) x = (Nat.card (SupportedCube s (points K x : Set (ι → ℤ))) : ℂ) /
      (x:ℂ)^Fintype.card (Axes s ι) := by
  have he := h.mixed_eq hx s (fun _ _ => 1)
  rw [supportedCubeSum_one] at he
  unfold density mask
  simpa only [mixedMoment,cubeTensor,map_one,prod_const_one] using he

theorem real_div_pow (a : ℂ) (x : ℝ) (d : ℕ) : (a/(x:ℂ)^d).re = a.re / x^d := by
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re]

theorem Body.norm_eq (h : Body K) (hx : 0 < x) (s : ℕ) (f : (ι → ℤ) → ℂ) :
    regionNorm K s f x =
      ((cubeMoment K s x f).re / (density (Directions.cubes K s) x).re) ^ ((2:ℝ)^s)⁻¹ := by
  rw [cubeMoment,h.mixed_eq hx,h.density_eq hx,real_div_pow,real_div_pow,
    div_div_div_cancel_right₀ (by positivity),Complex.natCast_re,regionNorm,finiteSupportGowersNorm]
  push_cast
  rfl

theorem Body.norm_limit (h : Body K) (hX : Tendsto X atTop atTop)
    {f : ℕ → (ι → ℤ) → ℂ} (hm : Tendsto (fun i => cubeMoment K s (X i) (f i)) atTop (𝓝 0)) :
    Tendsto (fun i => regionNorm K s (f i) (X i)) atTop (𝓝 0) := by
  have hd := (Complex.continuous_re.tendsto _).comp ((h.cubes s).density_limit hX)
  rw [Complex.ofReal_re] at hd
  have hh := ((Complex.continuous_re.tendsto _).comp hm).div hd (h.cubes s).volume_pos.ne'
  rw [Complex.zero_re,zero_div] at hh
  have ht := (Real.continuousAt_rpow_const 0 (((2:ℝ)^s)⁻¹) (Or.inr (by positivity))).tendsto.comp hh
  rw [Real.zero_rpow (by positivity)] at ht
  exact ht.congr' ((hX.eventually_gt_atTop 0).mono fun i hx => (h.norm_eq hx s (f i)).symm)

end Directions

end
end AffineElliott
end
