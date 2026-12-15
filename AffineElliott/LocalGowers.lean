module

public import AffineElliott.Model
public import OAI.Combinatorics.Progressions.Estimates.CyclicIntervalCubeComparison
public import OAI.Combinatorics.Progressions.Polynomial.PhasePreservingCauchySchwarz
public import OAI.Combinatorics.Progressions.Geometry.SupportedCubeUnitBounds

/-! # Paired translates dominate Gowers moments over any finite abelian group -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
open scoped BigOperators

variable {B G : Type*} [Fintype B] [Nonempty B] [AddCommMonoid G]

/-- A pair of independent translates, conjugating the second one. -/
def pairShift (v : B → G) (f : G → ℂ) (i j : B) (x : G) :=
  f (x + v i) * star (f (x + v j))

/-- An average over two choices per direction, with a fixed base. -/
def pairedBox (v : ℕ → B → G) : ℕ → (G → ℂ) → G → ℂ
  | 0, f, x => f x
  | d + 1, f, x => 𝔼 i, 𝔼 j, pairedBox v d (pairShift (v d) f i j) x

omit [Nonempty B] in
theorem pairShift_avg (v : B → G) (f : G → ℂ) (x : G) :
    (𝔼 i, 𝔼 j, (pairShift v f i j x).re) = ‖𝔼 i, f (x + v i)‖ ^ 2 := by
  simp only [← expect_re, pairShift, ← Finset.mul_expect, expect_star, ← Finset.expect_mul]
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [Nonempty B] in
theorem pairedBox_nonneg (v : ℕ → B → G) (d : ℕ) (f : G → ℂ) (x : G) :
    0 ≤ (pairedBox v (d+1) f x).re := by
  induction d generalizing f with
  | zero =>
    simp only [pairedBox, expect_re, pairShift_avg]
    exact sq_nonneg _
  | succ d ih =>
    rw [pairedBox, expect_re]
    refine Finset.expect_nonneg fun i _ => ?_
    rw [expect_re]
    exact Finset.expect_nonneg fun j _ => ih _

omit [Fintype B] [Nonempty B] in
theorem pairShift_bound {L : ℝ} (v : B → G) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ L)
    (i j : B) (x : G) : ‖pairShift v f i j x‖ ≤ L*L := by
  rw [pairShift, norm_mul, norm_star]
  exact mul_le_mul (hf _) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (hf x))

theorem pairedBox_bound {L : ℝ} (v : ℕ → B → G) (d : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ L)
    (x : G) : ‖pairedBox v d f x‖ ≤ L^(2^d) := by
  induction d generalizing f L with
  | zero => simpa [pairedBox] using hf x
  | succ d ih =>
    rw [pairedBox, pow_succ', pow_mul, sq]
    refine (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le univ_nonempty fun i _ => ?_)
    exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le univ_nonempty fun j _ =>
      ih (pairShift_bound _ hf i j))

omit [Nonempty B] in
theorem expect_pair_swap {H : Type*} [Fintype H] (F : B → B → H → ℝ) :
    (𝔼 h, 𝔼 i, 𝔼 j, F i j h) = 𝔼 i, 𝔼 j, 𝔼 h, F i j h := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun i _ => Finset.expect_comm _ _ _

variable {H : Type*} [AddCommGroup H] [Fintype H]

omit [Fintype B] [Nonempty B] [Fintype H] in
theorem pairShift_derivative (v : B → H) (f : H → ℂ) (i j : B) (h : H) :
    multiplicativeDerivative (pairShift v f i j) h =
    pairShift v (multiplicativeDerivative f h) i j := by
  funext x
  simp only [multiplicativeDerivative, pairShift, star_mul, star_star]
  rw [add_right_comm x h, add_right_comm x h]
  ring

/-- Each direction of a full Gowers moment can be localized to arbitrary
pairs of translates by the square-mean inequality. -/
theorem gowersMoment_pairShift (v : B → H) (d : ℕ) (f : H → ℂ) :
    (gowersMoment (d+1) f).re ≤ 𝔼 i, 𝔼 j, (gowersMoment d (pairShift v f i j)).re := by
  induction d generalizing f with
  | zero =>
    rw [gowersMoment_one]
    simp only [gowersMoment, expect_re]
    rw [← expect_pair_swap (fun i j x => (pairShift v f i j x).re)]
    simp_rw [pairShift_avg]
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h := norm_expect_sq_le_expect_norm_sq (fun x => 𝔼 i, f (x + v i))
    rw [Finset.expect_comm] at h
    have htr (i : B) : (𝔼 x, f (x + v i)) = 𝔼 x, f x :=
      Fintype.expect_equiv (Equiv.addRight (v i)) _ f (fun _ => rfl)
    simpa only [htr, Fintype.expect_const] using h
  | succ d ih =>
    rw [gowersMoment, expect_re]
    refine (Finset.expect_le_expect fun h _ => ih (multiplicativeDerivative f h)).trans_eq ?_
    rw [expect_pair_swap (fun i j h =>
      (gowersMoment d (pairShift v (multiplicativeDerivative f h) i j)).re)]
    simp only [← pairShift_derivative, expect_re, gowersMoment]

theorem gowersMoment_pairedBox (v : ℕ → B → H) (d : ℕ) (f : H → ℂ) :
    (gowersMoment d f).re ≤ 𝔼 x, (pairedBox v d f x).re := by
  induction d generalizing f with
  | zero => simp [gowersMoment, pairedBox]
  | succ d ih =>
    refine (gowersMoment_pairShift (v d) d f).trans ?_
    simp only [pairedBox, expect_re]
    rw [expect_pair_swap (fun i j x => (pairedBox v d (pairShift (v d) f i j) x).re)]
    exact Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun j _ => ih _

omit [Nonempty B] in
theorem pairedBox_zero (v : ℕ → B → G) (s : ℕ) (x : G) :
    pairedBox v s (fun _ => 0) x = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h (i j : B) : pairShift (v s) (fun _ => 0) i j = fun _ => 0 := by
      funext y
      simp [pairShift]
    simp [pairedBox, h, ih]

/-- All the arguments of the function lie between the base and the base
plus this width. No restriction on the spacings is needed. -/
def boxWidth (v : ℕ → B → ℕ) (s : ℕ) := ∑ d ∈ range s, univ.sup (v d)

omit [Nonempty B] in
theorem pairedBox_lift {N : ℕ} (v : ℕ → B → ℕ) (d : ℕ) (f : ℕ → ℂ)
    (g : ZMod N → ℂ) (y x : ℕ)
    (h : ∀ l ≤ boxWidth v d, g ((↑(x+l) : ZMod N)) = f (y+l)) :
    pairedBox (fun d i => (v d i : ZMod N)) d g x = pairedBox v d f y := by
  induction d generalizing f g with
  | zero => simpa [pairedBox] using h 0 (Nat.zero_le _)
  | succ d ih =>
    rw [pairedBox, pairedBox]
    refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun j _ => ih _ _ ?_
    intro l hl
    have ht (k : B) : g (↑(x+l) + (v d k : ZMod N)) = f (y+l+v d k) := by
      rw [← Nat.cast_add, add_assoc, add_assoc, h]
      unfold boxWidth
      rw [sum_range_succ]
      exact add_le_add hl (Finset.le_sup (f := v d) (mem_univ k))
    simp only [pairShift, ht]

/-- The integer cube norm on [a,a+m), translated to [0,m). The denominator
in its defining average is the number of admissible integer cubes. -/
def blockGowers (s : ℕ) (f : ℕ → ℂ) (a m : ℕ) :=
  finiteSupportGowersNorm s (Ico (0:ℤ) m) (fun z => f (a+z.toNat))

theorem blockGowers_nonneg (d : ℕ) (f : ℕ → ℂ) (a m : ℕ) :
    0 ≤ blockGowers (d+1) f a m := by
  have h := integerInterval_reflectsPairSums (3*m+1) 0 m (by omega)
  rw [blockGowers, finiteSupportGowersNorm_eq_restricted h]
  exact restrictedGowersNorm_nonneg _ _ _

theorem blockGowers_add (d : ℕ) (f g : ℕ → ℂ) (a m : ℕ) :
    blockGowers (d+1) (fun x => f x + g x) a m ≤
    blockGowers (d+1) f a m + blockGowers (d+1) g a m :=
  finiteSupportGowersNorm_add_of_embedding
    (integerInterval_reflectsPairSums (3*m+1) 0 m (by omega))
    d (fun z => f (a+z.toNat)) (fun z => g (a+z.toNat))

theorem blockGowers_le_one (d : ℕ) {f : ℕ → ℂ} (a m : ℕ)
    (hf : ∀ x ∈ Ico a (a+m), ‖f x‖ ≤ 1) : blockGowers (d+1) f a m ≤ 1 := by
  apply finiteSupportGowersNorm_le_one_of_embedding
    (integerInterval_reflectsPairSums (3*m+1) 0 m (by omega))
  intro z hz
  rw [mem_Ico] at hz
  exact hf _ (mem_Ico.mpr (by omega))

theorem blockGowers_le_two (d : ℕ) {f : ℕ → ℂ} (a m : ℕ)
    (hf : ∀ x ∈ Ico a (a+m), ‖f x‖ ≤ 2) : blockGowers (d+1) f a m ≤ 2 := by
  let g := fun x => f x / 2
  have hg : blockGowers (d+1) g a m ≤ 1 := by
    apply blockGowers_le_one
    intro x hx
    simp only [g, norm_div, Complex.norm_ofNat]
    linarith [hf x hx]
  have h := blockGowers_add d g g a m
  rw [show (fun x => g x + g x) = f by funext x; dsimp [g]; ring] at h
  linarith

def blockDensity (d : ℕ) : ℝ := 1 / ((d:ℝ)+2)^(d+2) * (1/3)^(d+2)

theorem blockDensity_pos (d : ℕ) : 0 < blockDensity d := by
  unfold blockDensity
  positivity

/-- Zero extension to the group of order 3m. -/
def cyclicBlock (f : ℕ → ℂ) (a m : ℕ) (x : ZMod (3*m)) :=
  if x.val < m then f (a+x.val) else 0

theorem cyclicBlock_cast {m : ℕ} (f : ℕ → ℂ) (a x : ℕ) (hx : x < 3*m) :
    cyclicBlock f a m x = if x < m then f (a+x) else 0 := by
  simp only [cyclicBlock, ZMod.val_natCast_of_lt hx]

theorem blockGowers_cyclic (d : ℕ) (f : ℕ → ℂ) (a m : ℕ) [NeZero m] :
    blockDensity d * blockGowers (d+1) f a m ^ (2^(d+1)) ≤
      (gowersMoment (d+1) (cyclicBlock f a m)).re := by
  have hm := NeZero.pos m
  let g := fun x : ZMod (3*m) => f (a+x.val)
  have h1 : (1:ℝ)/3 ≤ (m:ℝ)/↑(3*m) := by
    push_cast
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : blockGowers (d+1) f a m ≤
      finiteSupportGowersNorm (d+1) (Ico (0:ℤ) (0+m)) (fun x => g x) := by
    rw [zero_add]
    apply le_of_eq
    apply finiteSupportGowersNorm_congr_on
    intro z hz
    rw [mem_Ico] at hz
    have hn : (z : ZMod (3*m)) = (z.toNat : ZMod (3*m)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz.1]
    simp only [g, hn, ZMod.val_natCast_of_lt (show z.toNat < 3*m by omega)]
  have h3 := cyclicInterval_gowersNorm_lower_pow (N := 3*m) 0 m d (by omega) g
    (by norm_num : (0:ℝ) ≤ 1/3) (blockGowers_nonneg d f a m) h1 h2
  have h4 : (fun x => g x * finiteIndicator (cyclicInterval ((0:ℤ) : ZMod (3*m)) m) x) =
      cyclicBlock f a m := by
    funext x
    have hi : x ∈ cyclicInterval (0 : ZMod (3*m)) m ↔ x.val < m := by
      simp only [cyclicInterval, mem_image, mem_range, zero_add]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rwa [ZMod.val_natCast_of_lt (show i < 3*m by omega)]
      · intro hx
        exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
    simp [finiteIndicator, hi, cyclicBlock, g, mul_ite]
  rw [h4, gowersNorm_pow] at h3
  exact h3

theorem sum_except_right (N R : ℕ) (h p : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hh : ∀ x, h x ≤ L) (hp : ∀ x, 0 ≤ p x) (hok : ∀ x, x+R < N → h x ≤ p x) :
    (∑ x ∈ range N, h x) ≤ (∑ x ∈ range N, p x) + R*L := by
  let b := N-R
  have hb : b ≤ N := Nat.sub_le _ _
  have h1 : (∑ x ∈ range b, h x) ≤ ∑ x ∈ range N, p x := by
    refine (sum_le_sum fun x hx => hok x ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hb) fun x _ _ => hp x)
    have := mem_range.mp hx
    dsimp [b] at this
    omega
  have h2 : (∑ x ∈ Ico b N, h x) ≤ R*L := by
    refine (sum_le_card_nsmul _ _ L fun x _ => hh x).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by dsimp [b]; omega)) hL
  rw [← sum_range_add_sum_Ico h hb]
  exact add_le_add h1 h2

theorem sum_ZMod_cast {N : ℕ} [NeZero N] (F : ZMod N → ℝ) :
    (∑ x, F x) = ∑ x ∈ range N, F x := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h => ZMod.val_injective N h) ?_ (fun x _ => by rw [ZMod.natCast_zmod_val])
  exact fun n hn => ⟨n, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩

/-- A deterministic replacement for the interval tiling step. The main
term uses a single nonnegative function of the start, valid simultaneously
at all longer lengths. Only two right boundary strips contribute errors. -/
theorem blockGowers_pairedBox (v : ℕ → B → ℕ) (d : ℕ)
    {f : ℕ → ℂ} {L : ℝ} (hf : ∀ x, ‖f x‖ ≤ L) (a m : ℕ) (hm : 0 < m) :
    blockDensity d * blockGowers (d+1) f a m ^ (2^(d+1)) * (m:ℝ) ≤
    (∑ t ∈ Ico a (a+m), (pairedBox v (d+1) f t).re) +
      2 * boxWidth v (d+1) * L^(2^(d+1)) := by
  have : NeZero m := ⟨hm.ne'⟩
  let R := boxWidth v (d+1)
  let g := cyclicBlock f a m
  let u : ℕ → B → ZMod (3*m) := fun d i => v d i
  let G := fun x => (pairedBox u (d+1) g x).re
  let P := fun x => (pairedBox v (d+1) f (a+x)).re
  have hL := (norm_nonneg _).trans (hf 0)
  have hg : ∀ x, ‖g x‖ ≤ L := by
    intro x
    dsimp [g, cyclicBlock]
    split
    · exact hf _
    · simpa using hL
  have hG (x) : G x ≤ L^(2^(d+1)) :=
    (Complex.re_le_norm _).trans (pairedBox_bound u _ hg x)
  have h1 : (∑ x ∈ range m, G x) ≤
      (∑ x ∈ range m, P x) + R*L^(2^(d+1)) := by
    refine sum_except_right m R (fun x => G x) P _ (by positivity)
      (fun _ => hG _) (fun _ => pairedBox_nonneg _ _ _ _) ?_
    intro x hx
    apply le_of_eq
    exact congrArg Complex.re (pairedBox_lift v _ f g (a+x) x fun l hl => by
      change l ≤ R at hl
      dsimp [g]
      rw [cyclicBlock_cast _ _ _ (by omega), ite_eq_left (by omega), add_assoc])
  have h2 : (∑ x ∈ range (2*m), G (↑(m+x))) ≤ R*L^(2^(d+1)) := by
    have h0 := sum_except_right (2*m) R (fun x => G ↑(m+x)) (fun _ => 0) _
      (pow_nonneg hL (2^(d+1))) (fun _ => hG _) (fun _ => le_rfl)
    simp only [sum_const_zero, zero_add] at h0
    refine h0 fun x hx => ?_
    have he := pairedBox_lift v (d+1) (fun _ => 0) g 0 (m+x) fun l hl => by
      change l ≤ R at hl
      dsimp [g]
      rw [cyclicBlock_cast _ _ _ (by omega), ite_eq_right (by omega)]
    rw [pairedBox_zero] at he
    exact le_of_eq (congrArg Complex.re he)
  have h3 : blockDensity d * blockGowers (d+1) f a m ^ (2^(d+1)) ≤ 𝔼 x, G x :=
    (blockGowers_cyclic d f a m).trans (gowersMoment_pairedBox u _ _)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ (by positivity),
    sum_ZMod_cast, show range (3*m) = range (m+2*m) by congr 1; omega, sum_range_add] at h3
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h4 := add_le_add h1 h2
  refine (mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ ↑(3*m) by exact_mod_cast (show m ≤ 3*m by omega))
      (mul_nonneg (blockDensity_pos d).le
        (pow_nonneg (blockGowers_nonneg d f a m) _))).trans ?_
  exact h3.trans (h4.trans_eq (by dsimp [P, R]; ring))

end
end AffineElliott
end
