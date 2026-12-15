module

public import AffineElliott.Translate

/-! # Products of separate arrays at distinct integer sites -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
variable {ι : Type*} {J : Finset ι} {b : ι → ℤ} {f : ι → ℕ → Signal}
    {M H : ℕ} {X : ℕ → ℝ} {L R : ℕ → ℕ} {v : ℝ} {w : ℕ → ℕ → ℂ}

theorem negligible_restore {g : ℕ → ℕ → ℂ} (hX : Tendsto X atTop atTop)
    (hg : ∀ i n, ‖g i n‖ ≤ 1)
    (h : negligible X (fun i => ∑ n ∈ Ioc (max H (L i)) (R i), g i n)) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i), g i n) := by
  intro ε he
  have he' : 0 < ε/2 := by positivity
  filter_upwards [h _ he',(hX.const_mul_atTop he').eventually_ge_atTop (H:ℝ)] with i hi hx
  let T := Ioc (L i) (R i) \ Ioc (max H (L i)) (R i)
  have ht : T ⊆ Ioc 0 H := by
    intro n hn
    obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hn
    rw [Finset.mem_Ioc] at hu hv
    exact mem_Ioc.mpr (by omega)
  have hT : ‖∑ n ∈ T, g i n‖ ≤ H := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun n _ => hg i n)).trans
    exact (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => zero_le_one)).trans_eq (by simp)
  have hsub : Ioc (max H (L i)) (R i) ⊆ Ioc (L i) (R i) :=
    Ioc_subset_Ioc (le_max_right ..) le_rfl
  rw [← sum_sdiff hsub]
  change (H:ℝ) ≤ ε/2 * X i at hx
  exact (norm_add_le ..).trans ((add_le_add (hT.trans hx) hi).trans_eq (by ring))

theorem mixed_late (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (hs : ∀ j ∈ J, ArrayLimit X (f j))
    (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (hH : ∀ j ∈ J, (b j).natAbs ≤ H) (hl : ∀ i, H ≤ L i)
    (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i),
      w i n * ∏ j ∈ J, (f j i).value (translateN (b j) n)) := by
  classical
  obtain ⟨j₀,h₀⟩ := hJ
  let E := J.erase j₀
  let e := E.equivFin.symm
  let B := fun k => b (e k).val
  let F := fun i k => (f (e k).val i).value
  have he (k) := mem_erase.mp (show (e k).val ∈ J.erase j₀ from (e k).property)
  have hF (i k n) : ‖F i k n‖ ≤ 1 := @Signal.bound (f (e k).val i) n
  have hsep (k) : B k ≠ b j₀ := fun h => (he k).1 (hb (he k).2 h₀ h)
  choose ψ hψ using fun k => (hs _ (he k).2).fixed
  have hm := (hs _ h₀).translated hGRH hM hw hF
    (ψ := fun i k => ψ k i) hψ hsep (hH j₀ h₀) (fun k => hH _ (he k).2) hl hv hr
  intro ε hε
  filter_upwards [hm ε hε] with i hi
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_))) hi
  intro n _
  let A := fun j => (f j i).value (translateN (b j) n)
  have hA : (∏ j ∈ E, A j) = ∏ k, F i k (translateN (B k) n) := by
    rw [← prod_attach E A]
    exact (e.prod_comp (fun j : E => A j)).symm
  change w i n * (∏ j ∈ J, A j) = w i n * A j₀ * _
  rw [← mul_prod_erase J A h₀,mul_assoc,← hA]

/-- Separate rows, arbitrary conjugations absorbed in the rows, and any
bounded periodic weight, varying with the index. -/
theorem mixed_arrays (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hJ : J.Nonempty) (hb : Set.InjOn b (J : Set ι)) (hs : ∀ j ∈ J, ArrayLimit X (f j))
    (hM : 0 < M) (hw : ∀ i, Weight M (w i))
    (L : ℕ → ℕ) (hv : 0 < v) (hr : ∀ i, R i ≤ ⌊v*X i⌋₊) :
    negligible X (fun i => ∑ n ∈ Ioc (L i) (R i),
      w i n * ∏ j ∈ J, (f j i).value (translateN (b j) n)) := by
  let H := J.sup fun j => (b j).natAbs
  obtain ⟨j₀,h₀⟩ := hJ
  refine negligible_restore (H := H) (hs j₀ h₀).large ?_
    (mixed_late hGRH ⟨j₀,h₀⟩ hb hs hM hw (fun _ hj => le_sup (f := fun j => (b j).natAbs) hj)
      (fun _ => le_max_left ..) hv hr)
  intro i n
  rw [norm_mul,norm_prod]
  exact (mul_le_of_le_one_left (by positivity) ((hw i).2 n)).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => @Signal.bound (f j i) _))

end
end AffineElliott
end
