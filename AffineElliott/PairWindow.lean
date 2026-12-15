module

public import AffineElliott.PrimeCubes
public import AffineElliott.Progression

/-! # The common support of two distinct dilations fits in one dyad -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Katai
variable {a p q d l m w r : ℕ} {b : ℤ} {D G : ℕ → ℂ} {X ε : ℝ}

/-- Strictly between the two inverse dilations, to leave room for offsets. -/
def pairScale (p q : ℕ) := 2 / ((p:ℝ)+q)

theorem pairScale_pos (hp : 0 < p) (q : ℕ) : 0 < pairScale p q := by
  unfold pairScale
  positivity

theorem pairScale_le (hp : 0 < p) (hq : 0 < q) : pairScale p q ≤ 1 := by
  rw [pairScale,div_le_iff₀ (by positivity)]
  linarith [show (1:ℝ) ≤ p by exact_mod_cast hp,show (1:ℝ) ≤ q by exact_mod_cast hq]

theorem arg_in_dyad (hx : 0 < X) {n : ℕ} (h : primeArg a b p n ∈ closedDyad X) :
    X ≤ p*(n:ℝ) + primeOffset a b p ∧ p*(n:ℝ) + primeOffset a b p ≤ 2*X := by
  have he := (closedDyad_inScale hx.le).2 _ h
  have hpos : 0 < lin p (primeOffset a b p) n := Nat.cast_pos.mp (hx.trans_le he.1)
  have he' : (primeArg a b p n:ℝ) = p*(n:ℝ)+primeOffset a b p := by
    exact_mod_cast lin_pos_eq hpos
  rwa [he'] at he

theorem ordered_cover (a : ℕ) (b : ℤ) (hp : 0 < p) (hq : p < q) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, primeArg a b p n ∈ closedDyad X →
      primeArg a b q n ∈ closedDyad X → n ∈ closedDyad (pairScale p q*X) := by
  let u := pairScale p q
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (p:ℝ) < q := by exact_mod_cast hq
  have h₁ : 0 < 1-(p:ℝ)*u := by
    unfold u
    rw [sub_pos,pairScale,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have h₂ : 0 < 2*((q:ℝ)*u-1) := by
    refine mul_pos (by norm_num) ?_
    unfold u pairScale
    rw [sub_pos,← mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop h₁).eventually_ge_atTop (primeOffset a b p:ℝ),
    (tendsto_id.const_mul_atTop h₂).eventually_ge_atTop (-(primeOffset a b q:ℝ))]
    with X hx h h' n hn hn'
  have hh := arg_in_dyad hx hn
  have hh' := arg_in_dyad hx hn'
  change _ ≤ _*X at h h'
  have hu := pairScale_pos hp q
  rw [closedDyad,mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by positivity)]
  constructor
  · apply le_of_mul_le_mul_left _ hp'
    change (p:ℝ)*(u*X) ≤ _
    linarith
  apply le_of_mul_le_mul_left _ (hp'.trans hq')
  change _ ≤ (q:ℝ)*(2*(u*X))
  linarith

theorem pair_cover (a : ℕ) (b : ℤ) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, primeArg a b p n ∈ closedDyad X →
      primeArg a b q n ∈ closedDyad X → n ∈ closedDyad (pairScale p q*X) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact ordered_cover a b hp h
  filter_upwards [ordered_cover a b hq h] with X hi n hn hn'
  rw [show pairScale p q = pairScale q p by unfold pairScale;rw [add_comm]]
  exact hi n hn' hn

theorem connected_block (I : Finset ℕ) (hc : Set.OrdConnected (I : Set ℕ)) :
    ∃ u t : ℕ, I = Ico u (u+t) := by
  rcases I.eq_empty_or_nonempty with h|h
  · exact ⟨0,0,by simp [h]⟩
  have hm := I.min'_le _ (I.max'_mem h)
  refine ⟨I.min' h,I.max' h + 1 - I.min' h,?_⟩
  ext n
  rw [mem_Ico]
  constructor
  · intro hn
    have := I.min'_le _ hn
    have := I.le_max' _ hn
    omega
  intro hn
  exact hc.out (I.min'_mem h) (I.max'_mem h) ⟨hn.1,by omega⟩

end Katai

namespace Katai
variable {a p q d l m w r : ℕ} {b : ℤ} {D G : ℕ → ℂ} {X ε : ℝ}

theorem overlap (a : ℕ) (b : ℤ) (p q w r : ℕ) (hx : 0 ≤ X) :
    ∃ u t, ∀ n, n ∈ Ico u (u+t) ↔ n ∈ Ico w (w+r) ∧
      primeArg a b p n ∈ closedDyad X ∧ primeArg a b q n ∈ closedDyad X := by
  let I := (Ico w (w+r)).filter (fun n => primeArg a b p n ∈ closedDyad X ∧
    primeArg a b q n ∈ closedDyad X)
  have hc : Set.OrdConnected (I : Set ℕ) := by
    constructor
    intro i hi j hj n hn
    obtain ⟨hi,hip,hiq⟩ := mem_filter.mp hi
    obtain ⟨hj,hjp,hjq⟩ := mem_filter.mp hj
    have ht := (closedDyad_inScale hx).1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hi).1.trans hn.1,
      hn.2.trans_lt (mem_Ico.mp hj).2⟩,ht.out hip hjp
      ⟨lin_mono _ _ hn.1,lin_mono _ _ hn.2⟩,ht.out hiq hjq
      ⟨lin_mono _ _ hn.1,lin_mono _ _ hn.2⟩⟩
  obtain ⟨u,t,he⟩ := connected_block I hc
  exact ⟨u,t,fun n => by rw [← he];exact mem_filter⟩

theorem GoodPair.size [NeZero m] (h : GoodPair d a b p q l m w r D G ε)
    (hF : ∀ n ∈ Ico l (l+m), ‖row a b D G n‖ ≤ 1) (hG : ∀ n, ‖G n‖ ≤ 1) :
    ε * (3*m:ℝ) < (r:ℝ) := by
  let g := originalTest (d+1) l m (row a b D G) G
  have hg (n) : ‖g n‖ ≤ 1 := by
    unfold g originalTest
    rw [norm_mul]
    exact disk_weight_mul (hG _) (norm_nonneg _) (dualCube_disk _ (cyclicBlock_disk l hF) _)
  have hu (n) : ‖doubleRow a b p q g n‖ ≤ 1 := by
    rw [doubleRow,norm_mul,RCLike.norm_conj]
    exact disk_weight_mul (hg _) (norm_nonneg _) (hg _)
  apply lt_of_lt_of_le h
  simpa using norm_sum_le_of_le (Ico w (w+r)) (n := fun _ => (1:ℝ)) (fun n _ => hu n)

def PairBlock (d a : ℕ) (b : ℤ) (p q : ℕ) (G : ℕ → ℂ) (X ε : ℝ) :=
  ∃ u r : ℕ, 0 < r ∧ ε*X ≤ r ∧ Ico u (u+r) ⊆ closedDyad (pairScale p q*X) ∧
    (∀ n ∈ Ico u (u+r), primeArg a b p n ∈ closedDyad X ∧
      primeArg a b q n ∈ closedDyad X) ∧
    ε ≤ blockGowers (pairOrder (d+1)) (doubleRow a b p q G) u r

theorem block_pairs (ha : 0 < a) (b : ℤ) (M d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Finset ℕ) (ε : ℝ), 0 < ε ∧
      (∀ p ∈ A, p.Prime ∧ (p:ZMod a) = 1 ∧ M < p) ∧
      ∀ᶠ X : ℝ in atTop, ∀ (D G : ℕ → ℂ), (∀ n, 0 < n → ‖D n‖ ≤ 1) →
      (∀ p ∈ A, PrimeRule D p) → (∀ n, ‖G n‖ ≤ 1) → (∀ n, n ∉ closedDyad X → G n = 0) →
      δ ≤ globalGowers (d+1) (row a b D G) X →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ PairBlock d a b p q G X ε := by
  obtain ⟨A,c,ε,hc,hc',hε,hA,h⟩ := dyadic_pairs ha b M d hδ
  refine ⟨A,ε,hε,hA,?_⟩
  have he : ∀ᶠ X : ℝ in atTop, ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ n : ℕ,
      primeArg a b p n ∈ closedDyad X → primeArg a b q n ∈ closedDyad X →
        n ∈ closedDyad (pairScale p q*X) := by
    refine (eventually_all_finset A).mpr fun p hp => (eventually_all_finset A).mpr fun q hq => ?_
    by_cases hn : p = q
    · exact Eventually.of_forall fun _ hne => (hne hn).elim
    exact (pair_cover a b (hA _ hp).1.pos (hA _ hq).1.pos hn).mono fun X hx _ => hx
  filter_upwards [h,he,window_card_bounds hc hc',maps_all ha b zero_lt_one,
    eventually_ge_atTop (4:ℝ)] with X h hi hs hm hx D G hD hr hG hg hu
  obtain ⟨p,hp,q,hq,hpq,_,_,inst,hgood⟩ := h D G hD hr hG hg hu
  have hx' : 0 < X := by linarith
  obtain ⟨u,t,ht⟩ := overlap a b p q ⌈c*X⌉₊ (#(scaledWindow c (1/4) X)) hx'.le
  have his := fun n => (ht n).mp
  have hj := show Ico u (u+t) ⊆ Ico ⌈c*X⌉₊ (⌈c*X⌉₊ + #(scaledWindow c (1/4) X)) from
    fun _ hn => (his _ hn).1
  have hh := hgood.restrict hj (by
    intro n hn hne
    by_cases h₁ : primeArg a b p n ∈ closedDyad X
    · have h₂ : primeArg a b q n ∉ closedDyad X := fun h₂ => hne ((ht _).mpr ⟨hn,h₁,h₂⟩)
      simp [doubleRow,hg _ h₂]
    simp [doubleRow,hg _ h₁])
  have hf : maps a b (prefixFactor a * dyadSize X) (Ico ⌈X⌉₊ (⌈X⌉₊+dyadSize X)) := by
    rw [← closedDyad_eq hx]
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := (closedDyad_inScale hx'.le).2 n hn
    exact hm n (by simpa) hn₂
  have hF := row_disk hf hD hG
  have hsize : ε*X < (t:ℝ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hε.le) (hh.size hF hG)
    linarith [dyadSize_lower hx]
  have ht' := Nat.cast_pos.mp ((mul_pos hε hx').trans hsize)
  have hzero : G 0 = 0 := hg 0 (fun h =>
    (not_le.mpr hx') (by simpa using ((closedDyad_inScale hx'.le).2 _ h).1))
  refine ⟨p,hp,q,hq,hpq,u,t,ht',hsize.le,fun n hn =>
    hi p hp q hq hpq n (his _ hn).2.1 (his _ hn).2.2,fun n hn => (his _ hn).2,
      (hh.lower hzero hF ht' ?_).le⟩
  have ht'' : t ≤ #(scaledWindow c (1/4) X) := by simpa using card_le_card hj
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  linarith [show (t:ℝ) ≤ _ from (Nat.cast_le.mpr ht''),hs.2.1,dyadSize_lower hx]

end Katai

end
end AffineElliott
end
