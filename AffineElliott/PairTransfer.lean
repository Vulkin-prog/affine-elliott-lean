module

public import AffineElliott.FastCapture
public import AffineElliott.PolyCut

/-! # Eliminating a free multiplier by estimates on the doubled rows -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X : ℕ → ℝ} {D w : ℕ → ℕ → ℂ} {F G : ℕ → Fin k → ℕ → ℂ}
    {ε δ : ℝ}

/-- The vanishing form of the criterion uses each fixed pair separately. -/
theorem kill {a : ℕ} {b : ℤ} (ha : 0 < a) (d N : ℕ) (hX : Tendsto X atTop atTop)
    {V : ℕ → ℕ → ℂ} (hb : ∀ᶠ i in atTop, ∀ n, 0 < n → ‖D i n‖ ≤ 1)
    (hr : ∀ p : ℕ, p.Prime → ∀ᶠ i in atTop, PrimeRule (D i) p)
    (hg : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 1)
    (hv : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → N < p →
      (p:ZMod a) = 1 → (q:ZMod a) = 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ¬ Katai.PairBlock d a b p q (mask (X i) (V i)) (X i) ε) :
    Tendsto (fun i => globalGowers (d+1) (Katai.row a b (D i) (V i)) (X i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨A,ε,hε,hA,h⟩ := Katai.block_pairs ha b N d hδ
  have he := (eventually_all_finset A).mpr fun p hp => hr p (hA p hp).1
  have hh : ∀ᶠ i in atTop, ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      ¬ Katai.PairBlock d a b p q (mask (X i) (V i)) (X i) ε := by
    simp only [eventually_all_finset]
    intro p hp q hq
    by_cases hn : p = q
    · simp [hn]
    exact (hv _ _ (hA p hp).1 (hA q hq).1 hn (hA p hp).2.2
      (hA p hp).2.1 (hA q hq).2.1 ε hε).mono fun _ hi _ => hi
  filter_upwards [hb,hg,he,hh,hX.eventually h,hX.eventually_ge_atTop 4]
    with i hD hV h' hh' hi hxi
  rw [dist_zero_right,Real.norm_of_nonneg (show 0 ≤ globalGowers (d+1)
    (Katai.row a b (D i) (V i)) (X i) from blockGowers_nonneg _ _ _ _),← mask_global _ _ hxi]
  apply lt_of_not_ge
  intro hl
  have hm := mask_bounds hV (X i)
  obtain ⟨p,hp,q,hq,hne,hpq⟩ := hi _ _ hD h' hm.1 hm.2 hl
  exact hh' _ hp _ hq hne hpq

theorem sub_half {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(x-y)/2‖ ≤ 1 := by
  rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
  linarith [norm_sub_le x y]

end Paired

theorem SwitchRule.switched {X : ℕ → ℝ} {k M u : ℕ} {F G : ℕ → Fin k → ℕ → ℂ}
    (h : SwitchRule X M F G) (f : Fin u → Fin k) (b s : Fin u → Bool) :
    SwitchRule X M (fun i => AffineElliott.switched f b s (F i) (G i))
      (fun i => chosen f b (G i)) := by
  intro t A B ha j e r w hw
  let j' := fun l => f (j l)
  let e' := fun l => if b (j l) then !(e l) else e l
  let r' := fun l => r l && s (j l)
  have he (l : Fin t) (x : ℂ) : conjChoice (e l) (conjChoice (b (j l)) x) =
      conjChoice (e' l) x := by
    unfold e'
    cases b (j l) <;> cases e l <;> simp
  apply (h t A B ha j' e' r' w hw).congr
  refine Eventually.of_forall fun i => ?_
  have h₁ : AffineElliott.switched j e r (AffineElliott.switched f b s (F i) (G i))
      (chosen f b (G i)) = AffineElliott.switched j' e' r' (F i) (G i) := by
    funext l n
    simp only [AffineElliott.switched,chosen,ite_apply,j',r']
    by_cases hr : r l = true <;> by_cases hs : s (j l) = true <;> simp [hr,hs,he]
  have h₂ : chosen j e (chosen f b (G i)) = chosen j' e' (G i) := by
    funext l n
    exact he l _
  rw [h₁,h₂]

theorem SwitchRule.blocks {X : ℕ → ℝ} {k M : ℕ} {F G : ℕ → Fin k → ℕ → ℂ}
    {a : Fin k → ℕ} {b : Fin k → ℤ} {w : ℕ → ℕ → ℂ} {ε δ : ℝ}
    (h : SwitchRule X M F G) (ha : Forms a b)
    (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hf : ∀ᶠ i in atTop, ∀ j n, ‖F i j n‖ ≤ 1)
    (hg : ∀ᶠ i in atTop, ∀ j n, ‖G i j n‖ ≤ 1)
    (d : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ u r : ℕ, ε * X i ≤ r → Ico u (u+r) ⊆ closedDyad (X i) →
      blockGowers (d+1) (rowDifference a b (F i) (G i) (w i)) u r < δ := by
  refine separated_blocks hX ?_ (h.separated ha (formGap_spec a b) hX hw) d hε hδ
  filter_upwards [hf,hg] with i h₁ h₂ n
  exact (norm_sub_le _ _).trans ((add_le_add (siteRow_bound a b h₁ (hw i) n)
    (siteRow_bound a b h₂ (hw i) n)).trans_eq (by norm_num))

end
end AffineElliott
end
