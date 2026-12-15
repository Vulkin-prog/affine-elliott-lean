module

public import AffineElliott.Sampling
public import AffineElliott.OneArray
public import AffineElliott.NilSources
public import AffineElliott.Harmonic

/-! # Rational translates with one distinguished occurrence -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LimitLaw
open ErdosGRH
open Chowla (Signal)
variable {X : ℕ → ℝ} {s : ℕ → Signal} {d : ℕ → ℕ → ℂ}
  {M k : ℕ} {q : ℚ} {j : Fin k → ℚ} {c : Fin k → Bool}
  {I : ℕ → Finset ℕ} {w : ℕ → ℕ → ℂ} {a b : ℝ}

def turn (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

@[simp] theorem norm_turn (b : Bool) (z : ℂ) : ‖turn b z‖ = ‖z‖ := by
  cases b <;> simp [turn]

theorem turn_mul (b : Bool) (x y : ℂ) : turn b (x*y) = turn b x * turn b y := by
  cases b <;> simp [turn]

def monomial (j : Fin k → ℚ) (c : Fin k → Bool) (x : ℚ → ℂ) :=
  ∏ r, turn (c r) (x (j r))

/-- Rational letter at the translate n + q. The denominator is unchanged
by integral translation and the numerator is q.den * n + q.num. -/
def sample (σ : Signal) (d : ℕ → ℂ) (n : ℕ) (q : ℚ) : ℂ :=
  if lin q.den q.num n = 0 then 0 else conj (d q.den) * σ.value (lin q.den q.num n)

theorem turn_dilations {f ω : ℕ → ℕ → ℂ} (h : FixedDilations f ω) (b : Bool) :
    FixedDilations (fun i n => turn b (f i n)) (fun i n => turn b (ω i n)) := by
  intro m hm
  filter_upwards [h m hm] with i hi
  exact ⟨by rw [norm_turn,hi.1],fun n hn => by rw [hi.2 n hn,turn_mul]⟩

theorem separated (hj : ∀ r, j r ≠ q) (r : Fin k) :
    (q.den:ℤ)*(j r).num ≠ (j r).den*q.num := by
  intro h
  exact hj r (Rat.eq_iff_mul_eq_mul.mpr (by rwa [mul_comm (_:ℤ),mul_comm _ q.num] at h))

def entry (σ : Signal) (d : ℕ → ℂ) (q : ℚ) (j : Fin k → ℚ)
    (c : Fin k → Bool) (w : ℕ → ℂ) (n : ℕ) :=
  w n * sample σ d n q * monomial j c (sample σ d n)

theorem entry_norm (σ : Signal) (d : ℕ → ℂ) (q : ℚ) (j : Fin k → ℚ)
    (c : Fin k → Bool) (w : ℕ → ℂ) (I : Finset ℕ)
    (hd : ∀ n, 0 < n → ‖d n‖ = 1)
    (hp : ∀ n ∈ I, 0 < lin q.den q.num n)
    (hp' : ∀ r, ∀ n ∈ I, 0 < lin (j r).den (j r).num n) :
    ‖∑ n ∈ I, entry σ d q j c w n‖ =
    ‖anchoredSum q.den q.num (fun r => (j r).den) (fun r => (j r).num)
      σ.value (fun r n => turn (c r) (σ.value n)) w I‖ := by
  let z := conj (d q.den) * ∏ r, turn (c r) (conj (d (j r).den))
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_mul,RCLike.norm_conj,hd q.den q.den_pos,one_mul,norm_prod]
    exact prod_eq_one fun r _ => by rw [norm_turn,RCLike.norm_conj,hd _ (j r).den_pos]
  rw [← one_mul (‖anchoredSum ..‖),← hz,← norm_mul]
  congr 1
  rw [anchoredSum,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  simp only [entry,monomial,sample,ite_eq_right (hp n hn).ne',
    ite_eq_right (hp' _ n hn).ne',turn_mul,prod_mul_distrib,z]
  ring

theorem translate_num (n : ℕ) (q : ℚ) : ((n:ℚ) + q).num = (q.den:ℤ)*n+q.num := by
  have h := Rat.num_div_den (n + q)
  rw [Rat.natCast_add_den] at h
  have hd : (q.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have he : (((n:ℚ) + q).num:ℚ) = (q.den:ℚ)*n+q.num := by
    rw [(div_eq_iff hd).mp h,add_mul,mul_comm (n:ℚ),← (div_eq_iff hd).mp (Rat.num_div_den q)]
  exact_mod_cast he

theorem sample_eq (σ : Signal) (d : ℕ → ℂ) (n : ℕ) (q : ℚ) :
    sample σ d n q =
      if ((n:ℚ)+q).num ≤ 0 then 0
      else σ.value ((n:ℚ)+q).num.toNat * conj (d ((n:ℚ)+q).den) := by
  simp only [sample,lin,translate_num,Rat.natCast_add_den,Int.toNat_eq_zero,mul_comm]

/-- Repetitions and conjugates among all the remaining rational shifts are allowed. -/
theorem distinguished (hGRH : DirichletLNonvanishingRightOfHalf) (hs : ArrayLimit X s)
    (hd : ∀ i n, 0 < n → ‖d i n‖ = 1) (hj : ∀ r, j r ≠ q) (c : Fin k → Bool)
    (hM : 0 < M) (hw : ∀ i, Weight M (w i)) (hi : ∀ i, InScale (X i) (I i)) :
    negligible X (fun i => ∑ n ∈ I i, entry (s i) (d i) q j c (w i) n) := by
  obtain ⟨ω,hω⟩ := hs.fixed
  have ht := distinguished_sampling (a:=fun r => (j r).den) (b:=fun r => (j r).num)
    (b₀:=q.num) q.den_pos (fun r => (j r).den_pos) (separated hj) hs.large hi hM hw
    (fun i => @Signal.bound (s i)) (hs.prefix hGRH) hω
    (F:=fun i r n => turn (c r) ((s i).value n))
    (ψ:=fun i r n => turn (c r) (ω i n))
    (fun i r n => by rw [norm_turn]; exact (s i).bound n)
    (fun r => turn_dilations hω (c r))
  have ht' := negligible_of_tendsto hs.large ht
  have hp : ∀ᶠ i in atTop, ∀ r, ∀ n ∈ I i, 0 < lin (j r).den (j r).num n :=
    eventually_all.mpr fun r => scale_positive hs.large hi (j r).den_pos (j r).num
  intro ε hε
  filter_upwards [ht' ε hε,hp,scale_positive hs.large hi q.den_pos q.num] with i he hp' h₀
  rwa [entry_norm _ _ _ _ _ _ _ (hd i) h₀ hp']

end LimitLaw

end
end AffineElliott
end
