module

public import AffineElliott.BlockInverse

/-! # Limits of valuation truncations on residue rings -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M Q q : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {δ : ℝ}
    {w : ℕ → ℂ} {F : Fin k → ℕ → ℂ}

/-- Integrate a product of functions stable at Q by its uniform residue approximations.
At every cap both the Haar interpretation and the finite definition give the
average over a full set of residues modulo M times a power of Q. -/
def finiteMean (a : Fin k → ℕ) (b : Fin k → ℤ) (M Q : ℕ)
    (w : ℕ → ℂ) (F : Fin k → ℕ → ℂ) :=
  limUnder atTop fun J => blockAverage a b M Q J w F

theorem stable_finiteMean_limit (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, StableAt Q (F i)) :
    Tendsto (fun J => blockAverage a b M Q J w F) atTop (𝓝 (finiteMean a b M Q w F)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨L,hL⟩ := eventually_atTop.mp (capCost_small a b (show 0 < ε/3 by positivity))
  refine ⟨L,fun J hJ J' hJ' => ?_⟩
  rw [dist_eq_norm]
  exact (stable_block_compare ha hM hQ hw hF J J').trans_lt (by linarith [hL J hJ,hL J' hJ'])

theorem finiteMean_limit (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, BasedOn Q (F i)) :
    Tendsto (fun J => blockAverage a b M Q J w F) atTop (𝓝 (finiteMean a b M Q w F)) :=
  stable_finiteMean_limit ha hM hQ hw (fun i => (hF i).stableAt)

theorem capCost_zero (a : Fin k → ℕ) (b : Fin k → ℤ) :
    Tendsto (capCost a b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))

theorem stable_finiteMean_error (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, StableAt Q (F i)) (J : ℕ) :
    ‖blockAverage a b M Q J w F - finiteMean a b M Q w F‖ ≤ capCost a b J := by
  have h := stable_finiteMean_limit ha hM hQ hw hF
  have ht := (tendsto_const_nhds (x:=capCost a b J)).add (capCost_zero a b)
  rw [add_zero] at ht
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h).norm) ht
    (Eventually.of_forall fun L => stable_block_compare ha hM hQ hw hF J L)

theorem finiteMean_error (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, BasedOn Q (F i)) (J : ℕ) :
    ‖blockAverage a b M Q J w F - finiteMean a b M Q w F‖ ≤ capCost a b J :=
  stable_finiteMean_error ha hM hQ hw (fun i => (hF i).stableAt) J

theorem stable_finiteMean_bound (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, StableAt Q (F i)) : ‖finiteMean a b M Q w F‖ ≤ 1 := by
  apply le_of_tendsto (stable_finiteMean_limit ha hM hQ hw hF).norm
  refine Eventually.of_forall fun J => ?_
  have h : Weight (capPeriod M Q J) w := hw.enlarge (dvd_mul_right _ _)
  exact cycle_norm (capPeriod_pos hM hQ _) (product_disk h
    (fun i => (hF i).weight hQ _ _) a b).2

theorem finiteMean_bound (ha : Forms a b) (hM : 0 < M) (hQ : 0 < Q) (hw : Weight M w)
    (hF : ∀ i, BasedOn Q (F i)) : ‖finiteMean a b M Q w F‖ ≤ 1 :=
  stable_finiteMean_bound ha hM hQ hw (fun i => (hF i).stableAt)

/-- A common modulus is allowed to grow as any fixed power of the primitive
conductor detected at one site. The other primes of the common modulus can
carry arbitrary valuation phases throughout the product. -/
theorem conductor_bound (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : Forms a b) (hM : 0 < M) (hδ : 0 < δ) (d : ℕ) :
    ∃ T : ℕ, ∀ (q Q : ℕ), 0 < q → q ≤ Q → Q ≤ q^d →
    ∀ w : ℕ → ℂ, Weight M w → ∀ F : Fin k → ℕ → ℂ, (∀ i, BasedOn Q (F i)) →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ j, CharacterAway Q χ (F j) →
    δ ≤ ‖finiteMean a b M Q w F‖ → q ≤ T := by
  obtain ⟨L,T,h⟩ := block_vanish hGRH ha hM (half_pos hδ) d
  refine ⟨T,?_⟩
  intro q Q hq he hu w hw F hF χ hχ j hj hd
  by_contra! hT
  have hh := le_of_tendsto (finiteMean_limit ha hM (hq.trans_le he) hw hF).norm
    (show ∀ᶠ J : ℕ in atTop, ‖blockAverage a b M Q J w F‖ ≤ δ/2 from
      (eventually_ge_atTop L).mono fun J hJ => h J hJ q hT.le Q he hu w hw F hF χ hχ j hj)
  linarith

end
end AffineElliott
end
