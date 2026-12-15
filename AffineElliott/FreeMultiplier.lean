module

public import AffineElliott.PairSwitch

/-! # Transfer of a band comparison through an independent fixed-prime rule -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


def CubeSmall (X : ℕ → ℝ) (d : ℕ) (V : ℕ → ℕ → ℂ) :=
  Tendsto (fun i => globalGowers (d+1) (V i) (X i)) atTop (𝓝 0)

namespace CubeSmall
variable {X : ℕ → ℝ} {d : ℕ} {V U T : ℕ → ℕ → ℂ}

theorem bound (h : CubeSmall X d V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, globalGowers (d+1) (V i) (X i) < ε :=
  Tendsto.eventually_lt_const hε h

theorem of_bound (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, globalGowers (d+1) (V i) (X i) ≤ ε) :
    CubeSmall X d V := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h _ (half_pos hε)] with i hi
  rw [dist_zero_right,Real.norm_of_nonneg (show 0 ≤ globalGowers (d+1) (V i) (X i)
    from blockGowers_nonneg _ _ _ _)]
  exact hi.trans_lt (half_lt_self hε)

theorem congr (h : CubeSmall X d V) (hX : Tendsto X atTop atTop)
    (he : ∀ᶠ i in atTop, ∀ n ∈ closedDyad (X i), V i n = U i n) : CubeSmall X d U := by
  apply Tendsto.congr' _ h
  filter_upwards [hX.eventually_ge_atTop 4,he] with i hi hh
  exact blockGowers_congr fun n hn => hh n ((closedDyad_eq hi).symm.subset hn)

theorem add (h : CubeSmall X d V) (hu : CubeSmall X d U) :
    CubeSmall X d (fun i n => V i n + U i n) := by
  apply of_bound
  intro ε hε
  filter_upwards [h.bound (half_pos hε),hu.bound (half_pos hε)] with i hi hi'
  exact (blockGowers_add d _ _ _ _).trans ((add_le_add hi.le hi'.le).trans_eq (add_halves _))

theorem sub (h : CubeSmall X d V) (hu : CubeSmall X d U) :
    CubeSmall X d (fun i n => V i n - U i n) := by
  apply of_bound
  intro ε hε
  filter_upwards [h.bound (half_pos hε),hu.bound (half_pos hε)] with i hi hi'
  exact (blockGowers_sub d _ _ _ _).trans ((add_le_add hi.le hi'.le).trans_eq (add_halves _))

theorem scale (h : CubeSmall X d V) {u : ℕ → ℂ} {B : ℝ}
    (hB : 0 < B) (hu : ∀ᶠ i in atTop, ‖u i‖ ≤ B) :
    CubeSmall X d (fun i n => u i * V i n) := by
  apply of_bound
  intro ε hε
  filter_upwards [h.bound (div_pos hε hB),hu] with i hi hi'
  rw [globalGowers,blockGowers_scale]
  exact (mul_le_mul hi' hi.le (blockGowers_nonneg _ _ _ _) hB.le).trans_eq (mul_div_cancel₀ _ hB.ne')

theorem chain (h : CubeSmall X d (fun i n => V i n - U i n))
    (hu : CubeSmall X d (fun i n => U i n - T i n)) :
    CubeSmall X d (fun i n => V i n - T i n) := by
  simpa only [sub_add_sub_cancel] using h.add hu

end CubeSmall

namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X : ℕ → ℝ} {D w : ℕ → ℕ → ℂ} {F G : ℕ → Fin k → ℕ → ℂ}
    {ε δ : ℝ}

theorem transfer (ha : Forms a b) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (hb : ∀ᶠ i in atTop, ∀ n, 0 < n → ‖D i n‖ ≤ 1)
    (hr : ∀ p : ℕ, p.Prime → ∀ᶠ i in atTop, PrimeRule (D i) p)
    (hf : ∀ᶠ i in atTop, ∀ j n, ‖F i j n‖ ≤ 1)
    (hg : ∀ᶠ i in atTop, ∀ j n, ‖G i j n‖ ≤ 1)
    (hv : ∀ p q : ℕ, 0 < p → 0 < q →
      SwitchRule (fun i => Katai.pairScale p q * X i) M F G) (d : ℕ) :
    CubeSmall X d (fun i n => D i (lin (a 0) (b 0) n) *
      (tailRow a b (F i) (w i) n - tailRow a b (G i) (w i) n)) := by
  let V i := halfDifference a b (F i) (G i) (w i)
  have hbound : ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ 1 := by
    filter_upwards [hf,hg] with i h₁ h₂ n
    exact sub_half (siteRow_bound _ _ h₁ (hw i) n) (siteRow_bound _ _ h₂ (hw i) n)
  have hsmall : CubeSmall X d (fun i => Katai.row (a 0) (b 0) (D i) (V i)) := by
    by_cases hk : k = 0
    · subst k
      have he (i : ℕ) : F i = G i := funext fun j => Fin.elim0 j
      refine kill (ha.2.1 0) d 0 hX hb hr hbound ?_
      intro p q _ _ _ _ _ _ ε hε
      exact Eventually.of_forall fun i hi => by
        obtain ⟨u,t,_,_,_,_,hl⟩ := hi
        obtain ⟨r,he'⟩ := Nat.exists_eq_succ_of_ne_zero (pairOrder_pos d).ne'
        rw [he'] at hl
        have e : doubleRow (a 0) (b 0) p q (mask (X i) (V i)) = fun n => (0:ℂ)*(0:ℂ) := by
          funext n
          simp [V,halfDifference,he i,mask,doubleRow]
        rw [e,blockGowers_scale,norm_zero,zero_mul] at hl
        exact hε.not_ge hl
    obtain ⟨N,hN⟩ := forms ha (Nat.pos_of_ne_zero hk)
    refine kill (ha.2.1 0) d N hX hb hr hbound ?_
    intro p q hp hq hne hnp hep heq ε hε
    exact kill_pair (hN _ _ hp hq hne hnp hep heq) hp.pos hq.pos hX hw
      (hv _ _ hp.pos hq.pos) hf hg d hε
  apply (hsmall.scale (u:=fun _ => 2) (by norm_num : (0:ℝ) < 2)
    (Eventually.of_forall fun _ => (Complex.norm_ofNat 2).le)).congr hX
  exact Eventually.of_forall fun i n _ => by unfold Katai.row V halfDifference; ring

end Paired

end
end AffineElliott
end
