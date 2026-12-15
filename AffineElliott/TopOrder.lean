module

public import AffineElliott.SignEvents
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Exchangeability and atomlessness of the largest parts in a product of PD laws -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ProbabilityTheory MeasureTheory

def leading (x : SignedProfile) := topMass x.1

theorem leading_null (t : ℝ) : (signedPD : Measure SignedProfile) {x | leading x = t} = 0 := by
  rw [show {x | leading x = t} = {x | topMass x = t} ×ˢ (Set.univ : Set ℝ) by
    ext; simp [leading]]
  change ((pdLaw : Measure Profile).prod (fairSign : Measure ℝ)) _ = _
  rw [Measure.prod_prod, topMass_no_atoms, zero_mul]

@[fun_prop] theorem leading_continuous : Continuous leading :=
  topMass_continuous.comp continuous_fst

variable {k : ℕ}

theorem leading_tie {i j : Fin k} (hij : i ≠ j) :
    (jointPD k : Measure (Fin k → SignedProfile)) {z | leading (z i) = leading (z j)} = 0 := by
  let μ := (jointPD k : Measure (Fin k → SignedProfile))
  let ν := (signedPD : Measure SignedProfile)
  let U := {p : SignedProfile × SignedProfile | leading p.1 = leading p.2}
  have hu : MeasurableSet U := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have he : (ν.prod ν) U = 0 := by
    rw [Measure.prod_apply hu]
    have hs (x : SignedProfile) : ν (Prod.mk x ⁻¹' U) = 0 := by
      rw [show Prod.mk x ⁻¹' U = {y | leading y = leading x} by ext; simp [U,eq_comm]]
      exact leading_null _
    simp [hs]
  have hd : iIndepFun (fun i (z : Fin k → SignedProfile) => z i) μ :=
    iIndepFun_pi (μ:=fun _ => ν) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h (i : Fin k) : μ.map (fun z => z i) = ν := (measurePreserving_eval (fun _ => ν) i).map_eq
  have hm := (hd.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  rw [h,h] at hm
  rw [← hm,Measure.map_apply (by fun_prop) hu] at he
  exact he

theorem leading_injective (k : ℕ) :
    ∀ᵐ z ∂(jointPD k : Measure (Fin k → SignedProfile)), Function.Injective (leading ∘ z) := by
  have h : ∀ i j : Fin k, ∀ᵐ z ∂(jointPD k : Measure (Fin k → SignedProfile)),
      leading (z i) = leading (z j) → i = j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    rw [ae_iff]
    simpa [hij] using leading_tie hij
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with z hz
  exact fun {_ _} h => hz _ _ h

def topOrder (σ : Equiv.Perm (Fin k)) :=
  {z : Fin k → SignedProfile | StrictMono ((leading ∘ z) ∘ σ)}

theorem topOrder_open (σ : Equiv.Perm (Fin k)) : IsOpen (topOrder σ) := by
  have he : topOrder σ = ⋂ (i : Fin k) (j : Fin k) (_ : i < j),
      {z : Fin k → SignedProfile | leading (z (σ i)) < leading (z (σ j))} := by
    ext z
    simp only [topOrder,Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h _ _ e => h e, fun h _ _ e => h _ _ e⟩
  rw [he]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

theorem topOrder_null (σ : Equiv.Perm (Fin k)) :
    (jointPD k : Measure (Fin k → SignedProfile)) (frontier (topOrder σ)) = 0 := by
  apply measure_mono_null _ (ae_iff.mp (leading_injective k))
  intro z h hz
  have hm : Monotone ((leading ∘ z) ∘ σ) := by
    intro i j hij
    have hs : topOrder σ ⊆
        {z : Fin k → SignedProfile | leading (z (σ i)) ≤ leading (z (σ j))} :=
      fun _ h => StrictMono.monotone h hij
    exact closure_minimal hs (isClosed_le (by fun_prop) (by fun_prop)) h.1
  exact h.2 (by rw [(topOrder_open σ).interior_eq]; exact hm.strictMono_of_injective (hz.comp σ.injective))

theorem topOrder_symmetry (σ : Equiv.Perm (Fin k)) :
    (jointPD k : Measure (Fin k → SignedProfile)) (topOrder σ) =
    (jointPD k : Measure (Fin k → SignedProfile)) (topOrder (Equiv.refl _)) := by
  have hp := measurePreserving_piCongrLeft (fun _ : Fin k => (signedPD : Measure SignedProfile)) σ
  have he := hp.measure_preimage (topOrder_open σ).measurableSet.nullMeasurableSet
  rw [MeasurableEquiv.coe_piCongrLeft] at he
  rw [show (Equiv.piCongrLeft (fun _ => SignedProfile) σ) ⁻¹' topOrder σ =
      topOrder (Equiv.refl _) by
    ext z
    simp only [topOrder, Set.mem_preimage, Set.mem_ofPred_eq,Function.comp_def,
      Equiv.piCongrLeft_apply_apply, Equiv.refl_apply]] at he
  exact he.symm

theorem topOrder_disjoint (k : ℕ) :
    Pairwise (Function.onFun Disjoint (@topOrder k)) := by
  intro σ τ hστ
  refine Set.disjoint_left.mpr (fun z hσ hτ => ?_)
  let g := leading ∘ z
  have hs : StrictMono (g ∘ σ) := hσ
  have ht : StrictMono (g ∘ τ) := hτ
  have hi : Function.Injective g := by
    intro i j he
    obtain ⟨u,rfl⟩ := σ.surjective i
    obtain ⟨v,rfl⟩ := σ.surjective j
    exact congrArg σ (hs.injective he)
  have he := (Tuple.comp_sort_eq_comp_iff_monotone.mpr hs.monotone).trans
    (Tuple.comp_sort_eq_comp_iff_monotone.mpr ht.monotone).symm
  exact hστ (Equiv.ext fun x => hi (congrFun he x))

theorem topOrder_partition (k : ℕ) :
    (jointPD k : Measure (Fin k → SignedProfile)).real (⋃ σ, topOrder (k:=k) σ) = 1 := by
  have he : (⋃ σ, topOrder (k:=k) σ) =ᵐ[(jointPD k : Measure (Fin k → SignedProfile))]
      Set.univ := by
    filter_upwards [leading_injective k] with z hz
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    let σ := Tuple.sort (leading ∘ z)
    exact Set.mem_iUnion.mpr ⟨σ,(Tuple.monotone_sort _).strictMono_of_injective
      (hz.comp σ.injective)⟩
  rw [measureReal_congr he, probReal_univ]

theorem topOrder_probability (σ : Equiv.Perm (Fin k)) :
    (jointPD k : Measure (Fin k → SignedProfile)).real (topOrder σ) = 1/k.factorial := by
  have h := topOrder_partition k
  rw [measureReal_iUnion_fintype (topOrder_disjoint k) (fun τ =>
    (topOrder_open τ).measurableSet)] at h
  simp only [measureReal_def, topOrder_symmetry, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [measureReal_def, topOrder_symmetry, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    mul_comm]
  exact h

end
end AffineElliott
end
