module

public import AffineElliott.FreeDetection
public import AffineElliott.PolynomialInverse

/-! # Polynomial localization with one arbitrary divergent cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH
variable {k M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
  {v : Fin (k+1) → ℝ} {α K B R δ : ℝ} {X : ℕ → ℝ}
  {s : ℕ → Fin (k+1) → GeneralSite} {w : ℕ → ℕ → ℂ}
  {u : ℕ → ℝ} {c : ℕ → Fin k → Candidate} {e : ℕ → Fin (k+1) → Candidate}

theorem free_twist_capture (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hK : 1 ≤ K) (d : ℕ) (hδ : 0 < δ) :
    ∃ W : ℕ, K ≤ (W:ℝ) ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ (Y : ℝ) (s : Fin (k+1) → GeneralSite),
      FreeRange s Y α R → ∀ c, SystemFit (beta a b) s c Y K →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale Y I → ∀ p : Polynomial ℝ,
      p.natDegree ≤ d+1 → δ*Y ≤ ‖∑ n ∈ I, polyTwist (markedRow a b s w) p n‖ →
      δ/2*Y ≤ ‖∑ n ∈ I, polyTwist
        (capProfile a b Y 1 M W W (commonSites Y α s c) c w) p n‖ := by
  let W := fun i : ℕ => ⌈K⌉₊+i
  have hW : Tendsto W atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i ⌈K⌉₊) tendsto_id
  have hW' (i) : K ≤ (W i:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  choose R hR using fun i => eventually_atTop.mp
    ((split_grows zero_lt_one).eventually_ge_atTop (W i))
  let L (i : ℕ) := max (R i) (max 1 (i:ℝ))
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun i => (le_max_right _ _).trans (le_max_right ..)) tendsto_natCast_atTop_atTop
  by_contra! hn
  choose X s hs c hc w hw I hi p hp he hl using fun i => hn (W i) (hW' i)
    (L i) ((le_max_left ..).trans (le_max_right ..))
  have hx (i) := (hs i).1.trans (hs i).2.1
  have hX := tendsto_atTop_mono hx hL
  have hs' : FreeSites X s α := fun R => (hL.eventually_ge_atTop R).mono fun i h => (hs i).lower h
  have hz (i) := hR i (X i) ((le_max_left ..).trans (hx i))
  have hm (i j) : (c i j).q ≤ W i := Nat.cast_le (α:=ℝ) |>.mp (((hc i).2 j).1.trans (hW' i))
  have hg := free_cap hG ha hM hα hu hK hX hs' hw (Eventually.of_forall hc) hW
    (Eventually.of_forall fun i => ⟨hz i,hm i⟩) (d+1)
  obtain ⟨i,hy,hlog,hg'⟩ := ((hX.eventually_ge_atTop 4).and
    (((tendsto_log_atTop.comp hX).eventually_ge_atTop 1).and
      (hg.bound (cutLevel_pos d (half_pos (half_pos hδ)))))).exists
  have hy' : 0 < X i := by linarith
  have hcap := ampProduct_bound hy' zero_lt_one hlog (common_admissible hy' α (s i) (c i)) (c i)
  exact hg'.not_ge (twist_removal hy (hi i) hδ (hp i) (markedRow_bound (hw i) a b)
    (capProfile_bound hcap (hw i) (hm i) _ _ _) (he i) (hl i))

/-- Theorem 8.1, including the bounded-step progression and a single
denominator valid for all scales and for every interval test. -/
theorem free_polynomial (hG : FreeAssumption k) (ha : Forms a b) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (d : ℕ) (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧ (q:ℝ) ≤ K ∧
    ∀ (Y : ℝ) (s : Fin (k+1) → GeneralSite), FreeRange s Y α K →
      ∀ w : ℕ → ℂ, Weight M w → ∀ I : Finset ℕ, InScale Y I →
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        δ*Y ≤ ‖∑ n ∈ I, polyTwist (markedRow a b s w) p n‖ →
        Simultaneous (beta a b) (fun j => (s j).f) (fun j => (s j).cutoff) Y K ∧
        Detected Y K (markedRow a b s w) ∧ RationalBox d q Y K p := by
  obtain ⟨B,hB,hg⟩ := free_gowers hG ha hM hα hu (d+1) (cutLevel_pos d hδ)
  obtain ⟨W,hW,R,_,hr⟩ := free_twist_capture hG ha hM hα hu hB d hδ
  let L := slopeCost (beta a b) 0 * ((↑(k+1:ℕ):ℝ)*B)
  have hL : 0 ≤ L := mul_nonneg (slopeCost_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB))
  obtain ⟨q,hq,D,_,hd⟩ := weighted_weyl d _ (capModulus_pos hM W W) L hL _ (half_pos hδ)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hd.and ((eventually_ge_atTop 4).and
    ((eventually_ge_atTop (2*shiftRadius (beta a b))).and (tendsto_log_atTop.eventually_ge_atTop 1))))
  let K := max (max B R) (max A (max D (q:ℝ)))
  have h₁ : B ≤ K := (le_max_left ..).trans (le_max_left ..)
  have h₂ : max D (q:ℝ) ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨q,hq,K,hB.trans h₁,(le_max_right _ _).trans h₂,?_⟩
  intro Y s hs w hw I hi p hp he
  obtain ⟨hd',hy,hy',hl⟩ := hA Y (((le_max_left ..).trans (le_max_right ..)).trans
    (hs.1.trans hs.2.1))
  have hp' := hp.trans (Nat.le_succ d)
  have hx : 0 < Y := by linarith
  obtain ⟨⟨c,hc⟩,ht⟩ := hg Y s (hs.lower h₁) w hw
    (global_from_twist hy hi hδ (markedRow_bound hw a b) hp' he)
  refine ⟨(hc.enlarge hx.le h₁).simultaneous,ht.enlarge hx.le h₁,?_⟩
  have hsig := hr Y s (hs.lower ((le_max_right ..).trans (le_max_left ..))) c hc w hw I hi p hp' he
  have hm (j) : (c j).q ≤ W := Nat.cast_le (α:=ℝ) |>.mp (((hc.2 j).1).trans hW)
  have hweight : WeylWeight I Y (capModulus M W W) L
      (capProfile a b Y 1 M W W (commonSites Y α s c) c w) :=
    ⟨_,_, (capRow_weight a b W (s:=commonSites Y α s c) hw hm).scale
      (capAmplitude_bound (ampProduct_bound hx zero_lt_one hl (common_admissible hx α s c) c) W),
        SlowOn.log ha hy' hi hc.1,rfl⟩
  have hrat := hd' I hi _ hweight p hp hsig
  exact fun j hj hj' => (hrat j hj hj').trans (div_le_div_of_nonneg_right
    ((le_max_left _ _).trans h₂) (by positivity))

end
end AffineElliott
end
