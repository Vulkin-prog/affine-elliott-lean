module

public import AffineElliott.DimensionInduction

/-! # Encoding arbitrary subintervals in the one-block induction -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal
namespace FH

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {T : Nil G}

open Levels MarkedGraph
variable {D : ℕ → Scene} {r : ℝ}

/-- Insert zeros at the odd indices. This commutes with every odd
prime on the coprime arguments on which the rule is assumed. -/
def evenWord (u : Word) (n : ℕ) := if 2 ∣ n then u (n/2) else 0

theorem even_rule {u : Word} {p : ℕ} (hp : p.Prime) (h : 2 < p) (hu : PrimeRule u p) :
    PrimeRule (evenWord u) p := by
  obtain ⟨w,hw,he⟩ := hu
  refine ⟨w,hw,fun n hn hpn => ?_⟩
  have hn' : ¬ 2 ∣ p := fun d => (hp.eq_one_or_self_of_dvd 2 d).elim (by decide) h.ne
  by_cases hd : 2 ∣ n
  · obtain ⟨k,rfl⟩ := hd
    rw [mul_left_comm]
    simp only [evenWord,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact he k (by omega) (fun e => hpn (dvd_mul_of_dvd_right e 2))
  have h' := mt Nat.prime_two.dvd_mul.mp (not_or.mpr ⟨hn',hd⟩)
  simp [evenWord,hd,h']

theorem even_bound {u : Word} (hu : ∀ n, 0 < n → ‖u n‖ ≤ 1) (n : ℕ) (h : 0 < n) :
    ‖evenWord u n‖ ≤ 1 := by
  unfold evenWord
  split
  · exact hu _ (by omega)
  · simp

theorem mark_two (n : ℕ) :
    Band.mark (Law.primes 2) n = (6/5:ℝ) *
      ((if 2 ∣ n then (1:ℝ) else 0) + if 3 ∣ n then 1 else 0) := by
  have h : Law.primes 2 = {2,3} := by decide
  rw [Band.mark,Band.mass,h,sum_insert (by simp),sum_singleton,sum_insert (by simp),sum_singleton]
  norm_num

def masked (u : Word) (l m n : ℕ) :=
  if n ∈ Ico (2*l) (2*(l+m)) then evenWord u n else 0

/-- At even inputs the mark of the fixed band is at least one.
The signal therefore remains disk-valued after dividing it out. -/
def window (u : Word) (l m : ℕ) (hl : 0 < l) (hu : ∀ n, 0 < n → ‖u n‖ ≤ 1) : Scene where
  x := 1
  P := 0
  Q := 2
  h := 2*(l+m)
  S := ∅
  j := 0
  sig := {
    value := fun n => masked u l m n / (Band.mark (Law.primes 2) n:ℂ)
    phase := fun _ => 1
    unit := by simp
    bound := by
      intro n
      by_cases hn : n ∈ Ico (2*l) (2*(l+m))
      · by_cases he : 2 ∣ n
        · have h₁ : 1 ≤ Band.mark (Law.primes 2) n := by
            rw [mark_two,ite_eq_left he]
            split <;> norm_num
          rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
          refine div_le_one_of_le₀ ?_ (by linarith)
          rw [masked,ite_eq_left hn]
          exact (even_bound hu n (lt_of_lt_of_le (by omega) (mem_Ico.mp hn).1)).trans h₁
        simp [masked,evenWord,he]
      simp [masked,hn] }

variable {u : Word} {l m : ℕ} {hl : 0 < l} {hu : ∀ n, 0 < n → ‖u n‖ ≤ 1}

theorem tested_window (n) :
    tested (window u l m hl hu) n = masked u l m n := by
  simp only [tested,window,Scene.U,Band.F_zero,signalAt]
  split
  · subst n
    simp [masked,show ¬2*l ≤ 0 by omega]
  by_cases he : 2 ∣ n
  · have h₁ : 0 < Band.mark (Law.primes 2) n := by
      rw [mark_two,ite_eq_left he]
      split <;> norm_num
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h₁.ne')
  change masked u l m n / (Band.mark (Law.primes 2) n:ℂ) * _ = _
  simp [masked,evenWord,he]

theorem window_mass : (window u l m hl hu).massAt 1 ≤ 2 * (window u l m hl hu).h := by
  let N := 2*(l+m)
  change (∑ n ∈ Ico 1 (1+N), MarkedGraph.weight ∅ (Law.primes 2) 0 n) ≤ 2*(N:ℝ)
  simp only [prefix_eq,MarkedGraph.weight,Band.nu_zero,one_mul,mark_two,← mul_sum,sum_add_distrib]
  linarith [Katai.count_slice (p:=2) N (by decide),Katai.count_slice (p:=3) N (by decide),
    Nat.cast_nonneg (α:=ℝ) N]


theorem window_score (f : Word) :
    (window u l m hl hu).sizeAt 1 f = ‖∑ k ∈ Ico l (l+m), u k * f (2*k)‖ := by
  change ‖∑ n ∈ Ico 1 (1+2*(l+m)), tested (window u l m hl hu) n * f n‖ = _
  simp only [tested_window]
  congr 1
  symm
  refine sum_of_injOn (fun k => 2*k) (fun i _ j _ e => by dsimp at e;omega) ?_ ?_ ?_
  · intro k hk
    simp only [mem_coe,mem_Ico] at hk ⊢
    omega
  · intro n _ hn
    unfold masked evenWord
    split_ifs with ha hb
    · rw [mem_Ico] at ha
      exact (hn ⟨n/2,mem_Ico.mpr (by omega),by dsimp;omega⟩).elim
    all_goals simp
  · intro k hk
    have ht : 2*k ∈ Ico (2*l) (2*(l+m)) := by
      rw [mem_Ico] at hk ⊢
      omega
    simp [masked,ht,evenWord]

/-- Control of the sums on every subinterval and every single residue. -/
def quiet (u : Word) (l m q : ℕ) (b : ℝ) :=
  ∀ a v, l ≤ a → a ≤ v → v ≤ l+m → ∀ t < q,
    ‖∑ n ∈ Ico a v with n % q = t, u n‖ ≤ b

theorem quiet_weight {q a v : ℕ} {b : ℝ} {w : Word} (hq : 0 < q) (hc : quiet u l m q b)
    (ha : l ≤ a) (hv : a ≤ v) (hv' : v ≤ l+m) (hw : Function.Periodic w q)
    (hb : ∀ n, ‖w n‖ ≤ 1) : ‖∑ k ∈ Ico a v, u k * w (2*k)‖ ≤ q*b := by
  have hm : ∀ x ∈ Ico a v, x % q ∈ range q :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le ..).trans ?_
  suffices ∀ t ∈ range q, ‖∑ k ∈ Ico a v with k%q = t, u k * w (2*k)‖ ≤ b by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ this
  intro t ht
  have e : (∑ k ∈ Ico a v with k%q = t, u k * w (2*k)) =
      (∑ k ∈ Ico a v with k%q = t, u k) * w (2*t) := by
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have h : (2*k)%q = (2*t)%q := by
      rw [← (mem_filter.mp hk).2,Nat.mul_mod_mod]
    rw [← hw.map_mod_nat (2*k),h,hw.map_mod_nat]
  rw [e,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans (hc a v ha hv hv' t (mem_range.mp ht))

theorem simple_cap {f : Word} {b : ℝ} (hc : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ exp r → quiet u l m q b)
    (hb : 0 ≤ b) (hf : SimpleTest r f) :
    (window u l m hl hu).sizeAt 1 f ≤ exp r*b := by
  obtain ⟨a,v,q,w,hq,hq',hw,hb',he⟩ := hf
  let x := min (l+m) (max l ((a+1)/2))
  let y := max x (min (l+m) ((v+1)/2))
  have hxy : Ico x y = (Ico l (l+m)).filter (fun k => 2*k ∈ Ico a v) := by
    ext k
    simp only [mem_filter,mem_Ico,x,y]
    omega
  have e : (∑ k ∈ Ico l (l+m), u k * f (2*k)) = ∑ k ∈ Ico x y, u k * w (2*k) := by
    simp only [hxy,sum_filter,he,mul_ite,mul_zero]
  rw [window_score,e]
  exact (quiet_weight hq (hc _ hq hq') (by unfold x;omega) (le_max_left ..)
    (by unfold x;omega) hw hb').trans (mul_le_mul_of_nonneg_right hq' hb)


def Quiet (u : ℕ → Word) (l m : ℕ → ℕ) :=
  ∀ q, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, quiet (u i) (l i) (m i) q (ε*m i)

/-- Any fixed progression of primes congruent to one suffices. The
dilation identities may also omit an arbitrary fixed initial segment. -/
def AlongPrimes (u : ℕ → Word) :=
  (∀ i n, 0 < n → ‖u i n‖ ≤ 1) ∧ ∃ a M : ℕ, 0 < a ∧
  ∀ p : ℕ, p.Prime → (p:ZMod a) = 1 → M < p → ∀ᶠ i in atTop, PrimeRule (u i) p

def windows {u : ℕ → Word} {l : ℕ → ℕ} (m : ℕ → ℕ)
    (hl : ∀ i, 0 < l i) (hu : AlongPrimes u) (i : ℕ) :=
  window (u i) (l i) (m i) (hl i) (hu.1 i)

theorem window_data {u : ℕ → Word} {l m : ℕ → ℕ} (hl : ∀ i, 0 < l i)
    (hu : AlongPrimes u) (hm : Tendsto m atTop atTop) (hc : Quiet u l m) :
    PrefixData (windows m hl hu) where
  start i := by change ⌈(1:ℝ)⌉₊ = 1;simp
  pos i := by change 0 < 2*(l i+m i);have := hl i;omega
  growing := tendsto_atTop_mono (f:=m) (fun i => by change m i ≤ 2*(l i+m i);omega) hm
  factor := by
    obtain ⟨a,M,ha,hp⟩ := hu.2
    refine ⟨fun i => evenWord (u i),fun i => 2*l i,fun i => 2*(l i+m i),a,max M 2,ha,
      fun i => even_bound (hu.1 i),fun p hp' he h => ?_,fun i n => tested_window n⟩
    exact (hp p hp' he (by omega)).mono (fun _ h' => even_rule hp' (by omega) h')
  simple := by
    intro r
    let ε := (exp r * exp r)⁻¹
    have hε : 0 < ε := by unfold ε;positivity
    have hq : ∀ᶠ i in atTop, ∀ q ∈ Ioc 0 ⌈exp r⌉₊,
        quiet (u i) (l i) (m i) q (ε*m i) :=
      (eventually_all_finset _).mpr (fun q h => hc _ (mem_Ioc.mp h).1 _ hε)
    filter_upwards [hq] with i hi f hf hs
    have h' : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ exp r → quiet (u i) (l i) (m i) q (ε*m i) :=
      fun q hq he => hi _ (mem_Ioc.mpr ⟨hq,Nat.cast_le.mp (he.trans (Nat.le_ceil _))⟩)
    have e := hf.corr.trans (mul_le_mul_of_nonneg_left
      (simple_cap (hl:=hl i) (hu:=hu.1 i) h' (by positivity) hs) (exp_pos _).le)
    have hε' : exp r*(exp r*(ε*m i)) = (m i:ℝ) := by
      rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rw [hε'] at e
    change ((2*(l i + m i):ℕ):ℝ) ≤ m i at e
    have : 2*(l i+m i) ≤ m i := by exact_mod_cast e
    have := hl i
    omega

end FH

end
end AffineElliott
end
