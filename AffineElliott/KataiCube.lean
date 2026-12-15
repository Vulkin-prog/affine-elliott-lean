module

public import AffineElliott.KataiAffine
public import AffineElliott.CyclicCut

/-! # Exact two-cube transfer with integer support taken before reduction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
namespace Katai

variable {a p q N l m w r : ℕ} {b : ℤ} {F G D : ℕ → ℂ}

/-- The original row with its distinguished multiplier. -/
def row (a : ℕ) (b : ℤ) (D G : ℕ → ℂ) (n : ℕ) := D (lin a b n) * G n

def offset (a : ℕ) (b : ℤ) (p l w m : ℕ) : ZMod (3*m) :=
  (p:ZMod (3*m)) * w + (primeOffset a b p:ℤ) - l

theorem arg_cyclic (d : ℕ) [NeZero m] (F G : ℕ → ℂ) (l w : ℕ) (h : G 0 = 0)
    (a : ℕ) (b : ℤ) (p n : ℕ) :
    originalTest d l m F G (primeArg a b p n) =
      G (primeArg a b p n) * dualCube d (cyclicBlock F l m)
        (p • ((n:ZMod (3*m)) - w) + offset a b p l w m) := by
  rw [originalTest]
  by_cases he : primeArg a b p n = 0
  · rw [he,h,zero_mul,zero_mul]
  have hc : (primeArg a b p n : ZMod (3*m)) = p*(n:ZMod (3*m)) + (primeOffset a b p:ℤ) := by
    rw [← Int.cast_natCast,primeArg,lin_pos_eq (Nat.pos_of_ne_zero he)]
    push_cast
    rfl
  rw [hc,offset,nsmul_eq_mul]
  ring_nf

theorem double_cyclic (d : ℕ) [NeZero m] (F G : ℕ → ℂ) (l w : ℕ) (h : G 0 = 0)
    (a : ℕ) (b : ℤ) (p q n : ℕ) :
    doubleRow a b p q (originalTest d l m F G) n =
      doubleRow a b p q G n * (dualCube d (cyclicBlock F l m)
        (p • ((n:ZMod (3*m)) - w) + offset a b p l w m) *
        star (dualCube d (cyclicBlock F l m)
          (q • ((n:ZMod (3*m)) - w) + offset a b q l w m))) := by
  rw [doubleRow,doubleRow,arg_cyclic d F G l w h,arg_cyclic d F G l w h,map_mul,
    ← starRingEnd_apply]
  ring

theorem double_bound (d : ℕ) [NeZero m] (l w : ℕ) (h : G 0 = 0)
    (hF : ∀ n ∈ Ico l (l+m), ‖F n‖ ≤ 1) (a : ℕ) (b : ℤ) (p q : ℕ)
    (hr : 0 < r) (hm : 2*r < 3*m) :
    ‖∑ n ∈ Ico w (w+r), doubleRow a b p q (originalTest (d+1) l m F G) n‖ ≤
      (3*m:ℝ) * blockGowers (pairOrder (d+1)) (doubleRow a b p q G) w r := by
  simp only [double_cyclic _ F G l w h]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    pair_cube_sum d p q w r hr hm (offset a b p l w m) (offset a b q l w m)
      (doubleRow a b p q G) (cyclicBlock_disk l hF)

/-- A finite conclusion retaining the pair correlation before applying
Cauchy–Schwarz. Later applications can shrink the interval to the common support. -/
def GoodPair (d a : ℕ) (b : ℤ) (p q l m w r : ℕ) [NeZero m] (D G : ℕ → ℂ) (ε : ℝ) :=
  ε * (3*m:ℝ) <
    ‖∑ n ∈ Ico w (w+r), doubleRow a b p q
      (originalTest (d+1) l m (row a b D G) G) n‖

theorem row_disk (hI : maps a b N (Ico l (l+m))) (hD : ∀ n, 0 < n → ‖D n‖ ≤ 1)
    (hG : ∀ n, ‖G n‖ ≤ 1) :
    ∀ n ∈ Ico l (l+m), ‖row a b D G n‖ ≤ 1 := by
  intro n hn
  rw [row,norm_mul]
  exact disk_weight_mul (hD _ (mem_Ioc.mp (hI n hn)).1) (norm_nonneg _) (hG n)

theorem GoodPair.lower [NeZero m] {d : ℕ} {ε : ℝ}
    (h : GoodPair d a b p q l m w r D G ε) (h₀ : G 0 = 0)
    (hF : ∀ n ∈ Ico l (l+m), ‖row a b D G n‖ ≤ 1) (hr : 0 < r) (hm : 2*r < 3*m) :
    ε < blockGowers (pairOrder (d+1)) (doubleRow a b p q G) w r := by
  have h' := lt_of_lt_of_le h (double_bound d l w h₀ hF a b p q hr hm)
  rw [mul_comm ε] at h'
  exact lt_of_mul_lt_mul_left h' (by positivity)

theorem GoodPair.restrict [NeZero m] {d v t : ℕ} {ε : ℝ}
    (h : GoodPair d a b p q l m w r D G ε)
    (hi : Ico v (v+t) ⊆ Ico w (w+r))
    (hz : ∀ n ∈ Ico w (w+r), n ∉ Ico v (v+t) → doubleRow a b p q G n = 0) :
    GoodPair d a b p q l m v t D G ε := by
  unfold GoodPair at *
  rw [sum_subset hi]
  · exact h
  intro n hn he
  have h' := hz _ hn he
  simp only [doubleRow,mul_eq_zero,map_eq_zero] at h'
  rcases h' with h'|h' <;> simp [doubleRow,originalTest,h']

end Katai

namespace Katai

def prefixFactor (a : ℕ) := 4*a+2

theorem factor_pos (a : ℕ) : 0 < prefixFactor a := by unfold prefixFactor; omega

theorem cube_criterion {a : ℕ} (ha : 0 < a) (b : ℤ) (M d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : Finset ℕ) (ε : ℝ), 0 < ε ∧
      (∀ p ∈ A, p.Prime ∧ (p:ZMod a) = 1 ∧ M < p) ∧
      ∀ᶠ m : ℕ in atTop, ∀ [NeZero m] (l w r : ℕ),
      maps a b (prefixFactor a*m) (Ico l (l+m)) →
      maps a b (prefixFactor a*m) (Ico w (w+r)) →
      (∀ p ∈ A, covers a b p (Ico l (l+m)) (Ico w (w+r))) →
      ∀ (D G : ℕ → ℂ), (∀ n, 0 < n → ‖D n‖ ≤ 1) → (∀ p ∈ A, PrimeRule D p) →
      (∀ n, ‖G n‖ ≤ 1) → (∀ n, n ∉ Ico l (l+m) → G n = 0) →
      δ ≤ blockGowers (d+1) (row a b D G) l m →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ GoodPair d a b p q l m w r D G ε := by
  let B := (prefixFactor a:ℝ)
  let z := 3 * (blockDensity d * δ^(2^(d+1))) / B
  have hb : 0 < B := Nat.cast_pos.mpr (factor_pos _)
  have hz : 0 < z := by have := blockDensity_pos d; unfold z; positivity
  obtain ⟨A,ε,hε,hA,h⟩ := fixed_prime_criterion ha M hz
  refine ⟨A,ε,hε,hA,?_⟩
  have ht : Tendsto (fun m : ℕ => prefixFactor a * m) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (factor_pos a)) tendsto_id
  filter_upwards [ht.eventually h] with m hm inst l w r hI hJ hc D G hD he hG hg hl
  let F := row a b D G
  let g := originalTest (d+1) l m F G
  let f := transport a b (Ico l (l+m)) g
  have hF := row_disk hI hD hG
  have hbound : ∀ n, 0 < n → ‖f n‖ ≤ 1 := by
    intro n _
    refine transport_disk (fun t _ => ?_) n
    dsimp only [g,originalTest]
    rw [norm_mul]
    exact disk_weight_mul (hG _) (norm_nonneg _) (dualCube_disk _ (cyclicBlock_disk l hF) _)
  have hpos : z * ((prefixFactor a*m:ℕ):ℝ) ≤
      ‖∑ n ∈ Ioc 0 (prefixFactor a*m), D n * f n‖ := by
    rw [transport_sum ha hI,Nat.cast_mul]
    have eq : z*((prefixFactor a:ℝ)*m) = (3*m:ℝ)*(blockDensity d*δ^(2^(d+1))) := by
      change z*(B*m) = _
      unfold z
      field_simp
    rw [eq]
    refine le_trans ?_ (originalTest_lower d l m (fun n => D (lin a b n)) G)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ.le hl _) (blockDensity_pos d).le) (by positivity)
  obtain ⟨p,hp,q,hq,hpq,hpair⟩ := hm D f hD he hbound (transport_zero hI) hpos
  refine ⟨p,hp,q,hq,hpq,?_⟩
  have hg' (n) (hn : n ∉ Ico l (l+m)) : g n = 0 := by simp [g,originalTest,hg _ hn]
  rw [pair_sum ha hI hJ (hA p hp).1.pos (hA p hp).2.1 (hc p hp)
    (hA q hq).1.pos (hA q hq).2.1 (hc q hq) hg',Nat.cast_mul] at hpair
  have hh : (3:ℝ) ≤ prefixFactor a := by
    exact_mod_cast (show 3 ≤ prefixFactor a by unfold prefixFactor;omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg m)) hε.le) hpair
end Katai

end
end AffineElliott
end
