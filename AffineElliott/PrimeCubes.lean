module

public import AffineElliott.Comparable

/-! # Lemma 8.2 on the original integer support -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Katai

variable {a p q : ℕ} {b : ℤ} {X c : ℝ} {G : ℕ → ℂ}

theorem double_support {J : Finset ℕ} (hx : 0 < X) (hc : covers a b p (closedDyad X) J)
    (hg : ∀ n, n ∉ closedDyad X → G n = 0) (n : ℕ) (hn : n ∉ J) :
    doubleRow a b p q G n = 0 := by
  rw [doubleRow,hg _ ?_,zero_mul]
  intro hi
  have hpos : 0 < primeArg a b p n :=
    Nat.cast_pos.mp (hx.trans_le ((closedDyad_inScale hx.le).2 _ hi).1)
  have h' := hc _ hi (n:ℤ) (lin_pos_eq hpos).symm
  exact hn (by simpa using h'.2)

/-- The same finite set controls the preimage interval for all pairs. -/
theorem dyadic_pairs (ha : 0 < a) (b : ℤ) (M d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Finset ℕ) (c ε : ℝ), 0 < c ∧ c < 1/4 ∧ 0 < ε ∧
      (∀ p ∈ A, p.Prime ∧ (p:ZMod a) = 1 ∧ M < p) ∧
      ∀ᶠ X : ℝ in atTop, ∀ (D G : ℕ → ℂ), (∀ n, 0 < n → ‖D n‖ ≤ 1) →
      (∀ p ∈ A, PrimeRule D p) → (∀ n, ‖G n‖ ≤ 1) → (∀ n, n ∉ closedDyad X → G n = 0) →
      δ ≤ globalGowers (d+1) (row a b D G) X →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧
        (∀ n, n ∉ scaledWindow c (1/4) X → doubleRow a b p q G n = 0) ∧
        ε < windowGowers (pairOrder (d+1)) (doubleRow a b p q G) c (1/4) X ∧
        ∃ hm : NeZero (dyadSize X),
          @GoodPair d a b p q ⌈X⌉₊ (dyadSize X) ⌈c*X⌉₊ (#(scaledWindow c (1/4) X)) hm D G ε := by
  obtain ⟨A,ε,hε,hA,h⟩ := cube_criterion ha b (max M 12) d hδ
  let c := left A
  obtain ⟨hc,hc'⟩ := left_bounds A
  refine ⟨A,c,ε,hc,hc',hε,fun p hp => ⟨(hA p hp).1,(hA p hp).2.1,
    (le_max_left ..).trans_lt (hA p hp).2.2⟩,?_⟩
  have hl (p) (hp : p ∈ A) : 12 < p := (le_max_right ..).trans_lt (hA p hp).2.2
  filter_upwards [dyadSize_top.eventually h,cover_all hl a b,window_card_bounds hc hc',
    maps_all ha b hc,eventually_ge_atTop (4:ℝ)] with X h' he hs hm hx D G hD hr hG hg hu
  have hx' : 0 < X := by linarith
  have h₁ := dyadSize_pos hx
  have h₂ := dyadSize_lower hx
  have : NeZero (dyadSize X) := ⟨h₁.ne'⟩
  let J := scaledWindow c (1/4) X
  have hi : maps a b (prefixFactor a*dyadSize X) (closedDyad X) := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := (closedDyad_inScale hx'.le).2 n hn
    exact hm n (by dsimp [c] at *; nlinarith) hn₂
  have hj : maps a b (prefixFactor a*dyadSize X) J := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := (mem_scaledWindow (by positivity : 0 ≤ (1/4:ℝ)*X)).mp hn
    exact hm n hn₁ (by linarith)
  have eq := scaledWindow_eq c (1/4) X
  have he' := closedDyad_eq hx
  have hc₁ : maps a b (prefixFactor a*dyadSize X) (Ico ⌈X⌉₊ (⌈X⌉₊+dyadSize X)) := he' ▸ hi
  have hc₂ : maps a b (prefixFactor a*dyadSize X) (Ico ⌈c*X⌉₊ (⌈c*X⌉₊ + #J)) := by
    unfold J at *
    exact eq ▸ hj
  have hc₃ : ∀ p ∈ A, covers a b p (Ico ⌈X⌉₊ (⌈X⌉₊+dyadSize X))
      (Ico ⌈c*X⌉₊ (⌈c*X⌉₊ + #J)) := by
    rw [← he']
    change ∀ p ∈ A, covers a b p (closedDyad X) (Ico ⌈c*X⌉₊ (⌈c*X⌉₊ + #(scaledWindow c (1/4) X)))
    rw [← eq]
    exact he
  obtain ⟨p,hp,q,hq,hpq,hgood⟩ := h' _ _ _ hc₁ hc₂ hc₃ D G hD hr hG
    (by rw [← he'];exact hg) hu
  have hzero : G 0 = 0 := hg 0 (fun h =>
    (not_le.mpr hx') (by simpa using ((closedDyad_inScale hx'.le).2 _ h).1))
  have hsize : 2 * #J < 3*dyadSize X := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    unfold J c
    linarith [hs.2.1]
  exact ⟨p,hp,q,hq,hpq,double_support hx' (he p hp) hg,
    hgood.lower hzero (row_disk hc₁ hD hG) hs.2.2 hsize,‹NeZero (dyadSize X)›,hgood⟩

end Katai

/-- Lemma 8.2. The initial and final block normalizations are the exact
finite-support norms, and the prime list can avoid any prescribed initial segment. -/
theorem katai_cube {a : ℕ} (ha : 0 < a) (b : ℤ) (M d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {D : ℕ → ℕ → ℂ} (hr : FixedPrimeRule D)
    {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) :
    ∃ (A : Finset ℕ) (c C ε : ℝ), 0 < c ∧ c < C ∧ 0 < ε ∧
      (∀ p ∈ A, p.Prime ∧ (p:ZMod a) = 1 ∧ M < p) ∧
      ∀ᶠ i in atTop, ∀ G : ℕ → ℂ, (∀ n, ‖G n‖ ≤ 1) → (∀ n, n ∉ closedDyad (X i) → G n = 0) →
      δ ≤ globalGowers (d+1) (fun n => D i (lin a b n) * G n) (X i) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧
        (∀ n, n ∉ scaledWindow c C (X i) → doubleRow a b p q G n = 0) ∧
        ε < windowGowers (2*(2^(d+1)-1)) (doubleRow a b p q G) c C (X i) := by
  obtain ⟨A,c,ε,hc,hc',hε,hA,h⟩ := Katai.dyadic_pairs ha b M d hδ
  have hm := (eventually_all_finset A).mpr fun p hp => hr.2 _ (hA p hp).1
  refine ⟨A,c,1/4,ε,hc,hc',hε,hA,?_⟩
  filter_upwards [hX.eventually h,hm] with i he h' G hG hg hu
  obtain ⟨p,hp,q,hq,hpq,hz,hl,_⟩ := he _ G (hr.1 i) h' hG hg hu
  exact ⟨p,hp,q,hq,hpq,hz,hl⟩

end
end AffineElliott
end
