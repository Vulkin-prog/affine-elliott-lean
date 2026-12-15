module

public import AffineElliott.SpreadForms
public import AffineElliott.PacketLaw
public import AffineElliott.LocalTests
public import AffineElliott.Inverse

/-! # Local cancellation for a strong nonpretentious site -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open ErdosGRH

variable {k M q D : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {g : ℕ → ℂ} {j : Fin k}

theorem disk_choice (hg : MultiplicativeDisk g) (e : Bool) :
    MultiplicativeDisk (fun n => conjChoice e (g n)) :=
  ⟨by simp [hg.1], fun n hn => by rw [conjChoice_norm]; exact hg.2.1 _ hn,
   fun n m hn hm hc => by dsimp; rw [hg.2.2 n m hn hm hc, map_mul]⟩

theorem char_inverse [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ⁻¹ n = conj (χ n) := by
  rw [← MulChar.star_eq_inv]
  rfl

theorem twist_inverse [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    twist χ⁻¹ (-t) n = conj (twist χ t n) := by
  rw [twist, twist, char_inverse, ← arch_eq hn, ← arch_eq hn, arch_neg, map_mul]

theorem distance_inverse [NeZero q] (χ : DirichletCharacter ℂ q) (t Y : ℝ) (g : ℕ → ℂ) :
    distSq (fun n => conj (g n)) (twist χ⁻¹ (-t)) Y = distSq g (twist χ t) Y := by
  refine sum_congr rfl fun p hp => ?_
  have hp' : p.Prime := (mem_filter.mp hp).2
  rw [twist_inverse χ t hp'.pos, ← map_mul, Complex.conj_re]

theorem Strong.choice (hg : Strong g) (e : Bool) : Strong (fun n => conjChoice e (g n)) := by
  cases e with
  | false => exact hg
  | true =>
    intro q hq χ C
    have : NeZero q := ⟨hq.ne'⟩
    filter_upwards [hg q hq χ⁻¹ C] with T hT t ht
    have hh := hT (-t) (by simpa)
    rw [← distance_inverse, inv_inv, neg_neg] at hh
    exact hh

theorem closedDyad_prefix {Y : ℝ} (hY : 1 ≤ Y) (f : ℕ → ℂ) :
    (∑ x ∈ closedDyad Y, f x) = partialSum f ⌊2*Y⌋₊ - partialSum f (⌈Y⌉₊-1) := by
  have hc := Nat.ceil_pos.mpr (by linarith : 0 < Y)
  have hh := Nat.ceil_le_floor_add_one Y
  have hh' := Nat.floor_mono (show Y ≤ 2*Y by linarith)
  have he := sum_Ico_consecutive f (show 1 ≤ ⌈Y⌉₊ from hc)
    (show ⌈Y⌉₊ ≤ ⌊2*Y⌋₊+1 by omega)
  rw [Ico_add_one_right_eq_Icc, Ico_add_one_right_eq_Icc] at he
  rw [closedDyad,partialSum,partialSum,← he,← Ico_add_one_right_eq_Icc 1 (⌈Y⌉₊-1),
    show ⌈Y⌉₊-1+1=⌈Y⌉₊ by omega,add_sub_cancel_left]

theorem strong_dyad (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b) (hM : 0 < M)
    (hs : Strong g) {δ : ℝ} (hδ : 0 < δ) (j : Fin k) :
    ∀ᶠ Y : ℝ in atTop, ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ l, MultiplicativeDisk (f l)) →
      Weight M w → f j = g → ‖∑ x ∈ closedDyad Y, entry a b f w x‖ ≤ δ*Y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (strong_bound ha (inverse_at hGRH ha hM one_pos le_rfl)
      (by positivity : 0 < δ/4) j hs)
  filter_upwards [eventually_ge_atTop ((N:ℝ)+1)] with Y hx f w hf hw he
  have h0 : 1 ≤ Y := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hl : N+1 ≤ ⌈Y⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil _)
  have hr : N ≤ ⌊2*Y⌋₊ := Nat.le_floor (by linarith)
  have hlo : (↑(⌈Y⌉₊-1):ℝ) ≤ 2*Y :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans
      ((Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)).le.trans (by linarith))
  have hu := Nat.floor_le (by linarith : 0 ≤ 2*Y)
  rw [closedDyad_prefix h0]
  apply (norm_sub_le _ _).trans
  refine (add_le_add (hN _ hr f w hf hw he)
    (hN _ (by omega : N ≤ ⌈Y⌉₊-1) f w hf hw he)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hu hδ.le, mul_le_mul_of_nonneg_left hlo hδ.le]

variable {X : ℕ → ℝ} {w : ℕ → ℕ → ℂ} {f : ℕ → Fin k → ℕ → ℂ}

theorem elliott_separated (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hs : Strong g)
    (hf : ∀ i l, MultiplicativeDisk (f i l)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) (hgap : FormGap a b D) :
    SeparatedMoments D X (fun i => entry a b (f i) (w i)) := by
  intro ι _ hi v hv e δ hδ
  let t := (Fintype.equivFin (ι × Fin k)).symm
  let r := Classical.choice hi
  let u := t.symm (r,j)
  have h := strong_dyad hGRH (spread_forms ha hgap hv t) hM (hs.choice (e r)) hδ u
  filter_upwards [hX.eventually h] with i hi
  let F := fun l n => conjChoice (e (t l).1) (f i (t l).2 n)
  have he : F u = fun n => conjChoice (e r) (g n) := by
    simp [F,u,hj]
  refine le_trans (le_of_eq (congrArg Norm.norm ?_)) (hi F (shiftWord v e (w i))
    (fun _ => disk_choice (hf i _) _) (shiftWord_weight (hw i) v e) he)
  have hp (l n) : conjChoice (e (t l).1) (positivePart (f i (t l).2) n) =
      positivePart (F l) n := by
    by_cases h : n = 0 <;> simp [positivePart, F, h]
  change (∑ x ∈ closedDyad (X i),
    shiftWord v e (siteRow a b (fun l => positivePart (f i l)) (w i)) x) = _
  rw [shiftWord_joint t]
  simp only [hp,joint,entry]

/-- Theorem 6.2, second array. All functions except the specified strongly
nonpretentious site, as well as the periodic weights, may vary. -/
theorem local_elliott (hGRH : DirichletLNonvanishingRightOfHalf) (ha : Forms a b)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hs : Strong g)
    (hf : ∀ i l, MultiplicativeDisk (f i l)) (hw : ∀ i, Weight M (w i))
    (hj : ∀ i, f i j = g) {H : ℕ → ℕ} (hH : Tendsto H atTop atTop)
    (C : ℝ) (W : WordFamily) (d : ℕ) :
    Tendsto (fun i => maxTotal (X i) (H i) C (localTest W (d+1) (entry a b (f i) (w i))) / X i)
      atTop (𝓝 0) := by
  exact local_of_separated hX hH C W d (Nat.succ_pos _)
    (Eventually.of_forall fun i x => (bounded_entry a b (hf i) (hw i) x).trans (by norm_num))
    (elliott_separated hGRH ha hM hX hs hf hw hj (formGap_spec a b))

end
end AffineElliott
end
