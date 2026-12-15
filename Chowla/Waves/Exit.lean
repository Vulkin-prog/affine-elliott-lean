/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Waves.Short
public import Chowla.Waves.Across
public import Chowla.Ladder.Moments
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the original band at the longer length -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
set_option linter.concreteInstances false

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise


open Law Band Ladder

variable {H h B : ℕ} {W : Waves} {a : Word} {X Y r δ : ℝ}


section
variable [σ₀ : Signal]

/-- No identities beyond the finitely many small primes are needed. -/
def AtLength (H : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 2*H → ∀ n, signalAt (p*n) = rot p * signalAt n

theorem weighted_sign {p : ℕ} (hs : AtLength H) (hp : p.Prime) (h : p < H) (n : ℕ) :
    weighted H (p*n) = rot p * weighted H n := by
  have he : markMean H 0 (p*n) = markMean H 0 n := by
    simp only [markMean,expect_eq_sum_div_card]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨⟨hh,_⟩,hpr⟩ := mem_primes.mp hq
    have hd : ¬ q ∣ p := fun hh' => by have := Nat.le_of_dvd hp.pos hh'; omega
    simp [Erase.mark,hpr.dvd_mul,hd]
  rw [weighted, weighted, he, hs p hp (by omega)]
  ring

lemma singleton_mark {p : ℕ} (_hp : p.Prime) (n : ℕ) :
    mark {p} n = Erase.mark p n := by
  by_cases h : p ∣ n <;> simp [mark,mass,Erase.mark,h, Finset.filter_singleton]


theorem weighted_average (H : ℕ) (hs : AtLength H) (ha : Function.HasFiniteSupport a) :
    (ip (weighted H) a).re = 𝔼 p ∈ primes H, (ip plain (U {p} a)).re := by
  let f : ℕ → Word := fun p n => plain n * (Erase.mark p n : ℂ)
  have he (p) (hp : p ∈ primes H) : ip (f p) a = ip plain (U {p} a) := by
    have hh : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa using primes_prime p hp
    have hf : ∀ t ∈ ({p}:Finset ℕ), ∀ n, plain (t*n) = rot t * plain n := by
      intro t ht n
      exact hs t (hh t ht) (by rw [mem_singleton.mp ht]; exact (mem_primes.mp hp).1.2.le) n
    rw [← ip_mark hh ha hf]
    simp only [f,singleton_mark (primes_prime _ hp)]
  let S := (show (Function.support a).Finite from ha).toFinset
  have eq (g : Word) : (ip g a).re = ∑ n ∈ S, (g n * conj (a n) / (n:ℂ)).re := by
    rw [ip,tsum_eq_sum (s:=S) (fun n hn => ?_),Complex.re_sum]
    have he : a n = 0 := by simpa [S] using hn
    simp [he]
  rw [expect_eq_sum_div_card, ← sum_congr (s₂ := primes H) rfl
    (fun p hp => congrArg Complex.re (he p hp)),eq]
  simp_rw [eq]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [weighted, markMean, expect_eq_sum_div_card, f,plain,
    Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.div_natCast_re,
    zero_mul,mul_zero,sub_zero,add_zero]
  simp only [div_eq_mul_inv,sum_mul]
  rw [← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring


theorem exit_single (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (ha : InWindow Y 2 a) (hc : W.Aligned (B*H) 1 a) (p) (hp : p ∈ primes H) :
    (ip plain (U {p} a)).re ≤ 2 * best W plain (Y/H) h 3 := by
  obtain ⟨⟨h₁,h₂⟩,hpr⟩ := mem_primes.mp hp
  have hf : ∀ t ∈ ({p}:Finset ℕ), t.Prime := by simpa
  have hr : ∀ t ∈ ({p}:Finset ℕ), Y ≤ (t:ℝ) * (Y/H) ∧
      (t:ℝ) * (Y/H) ≤ Y * (2:ℝ)^(1:ℝ) := by
    intro t ht
    obtain rfl := (mem_singleton.mp ht).symm
    have h₁' : (H:ℝ) ≤ p := by exact_mod_cast h₁
    have h₂' : (p:ℝ) ≤ 2*H := by exact_mod_cast h₂.le
    rw [Real.rpow_one]
    constructor <;> field_simp <;> nlinarith
  have hw := ha.lower hf hr (by positivity) (by norm_num)
  have hlB : 0 < B := by omega
  have hlen : 0 < B*H := by positivity
  have hb' : ∀ t ∈ ({p}:Finset ℕ), 0 < t ∧ t*h ≤ B*H := by
    intro t ht
    rw [mem_singleton] at ht
    subst t
    exact ⟨hpr.pos,calc
      p*h ≤ 2*H*h := Nat.mul_le_mul_right h h₂.le
      _ = 2*h*H := by ring
      _ ≤ B*H := Nat.mul_le_mul_right H hb⟩

  have hlow := hc.lower_two hlen (fun p _ => weight_nonneg _ _)
    (sum_weight hf (singleton_nonempty _)) hb'
  rw [lowerAverage_band,mul_one] at hlow
  rw [show (2:ℝ)+1 = 3 by norm_num] at hw
  exact ip_le_cost_mul_best hh hw hlow

theorem exit_bound (hs : AtLength H) (hH : 0 < H) (hh : 0 < h) (hb : 2*h ≤ B) (hy : 0 < Y)
    (hp : (primes H).Nonempty) (hr : r ≤ 2) :
    best W (weighted H) Y (B*H) r ≤ 2 * best W plain (Y/H) h 3 := by
  apply best_le
  intro a ha hc
  rw [weighted_average H hs ha.finite]
  exact expect_le hp (fun p hp => exit_single hH hh hb hy (ha.mono hy hr) hc p hp)


end

/-- Only one sufficiently good unweighted length is needed at each tolerance. -/
def PlainDecay (u : Cut) (A : Source) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, 0 < h ∧
    Across fun N Z => best A.system (@plain (u.sig N)) Z h 3 ≤ ε

/-- The weighted raising step at any fixed length ratio. -/
def Change (A : Source) : Prop :=
  ∀ δ : ℝ, Small δ → ∀ B : ℕ, 2 ≤ B →
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ ∀ᶠ X : ℝ in atTop, ∀ [_σ : Signal], AtLength H →
      δ ≤ best A.system (weighted H) X H 1 →
        goal δ ≤ best A.system (weighted H) (B*X) (B*H) (target 1 δ)

theorem marked_of_plain {u : Cut} {A : Source} (h : PlainDecay u A) (hc : Change A) :
    MarkedDecay u A := by
  intro ε hε
  let δ : ℝ := min ε (1/1000)
  have hd : Small δ := ⟨by unfold δ; positivity,min_le_right ..⟩
  have hg := goal_pos δ
  obtain ⟨n,hn,hn'⟩ := h (goal δ/4) (by positivity)
  let B := 2*n
  have hb : 2 ≤ B := by unfold B; omega
  filter_upwards [hc δ hd B hb, eventually_gt_atTop 0] with H hH hH'
  have hb' : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hh : (0:ℝ) < H := by exact_mod_cast hH'
  have ht := hn'.mul (div_pos hb' hh)
  intro a b ha hb
  filter_upwards [Across.of_eventually hH.2 a b ha hb,ht a b ha hb,
    u.finite_acts (2*H),eventually_gt_atTop 0] with N hN hT hsig hpos X hX hX'
  let _ : Signal := u.sig N
  have hs : AtLength H := hsig
  have hx' : best A.system plain (B*X/H) n 3 ≤ goal δ/4 := by
    rw [mul_comm, mul_div_assoc,mul_comm]
    exact hT X hX hX'
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  by_contra! hf
  have hin := hN X hX hX' hs ((min_le_left ..).trans hf.le)
  have hle := exit_bound (W := A.system) hs hH' hn (B := B) (le_refl (2*n))
    (show 0 < (B:ℝ)*X by positivity) hH.1
    (show target 1 δ ≤ 2 by unfold target; linarith [hd.square_small])
  linarith only [hin,hle,hx',hg]

end Chowla.Wave
