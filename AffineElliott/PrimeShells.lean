module

public import AffineElliott.BandEnergy
public import AffineElliott.PrimeMesh
public import AffineElliott.Cutoff

/-! # Short intervals of logarithmic frequencies among the primes -/
open Real Finset Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott.Frequency
@[expose] public section

variable {a : ℕ → ℂ} {p j : ℕ} {L T : ℝ}

/-- Frequencies are logarithms in units of L. -/
def freq (L : ℝ) (p : ℕ) := log p / L

def boundary (L : ℝ) (j : ℕ) := exp (16^j * L)

def shell (L : ℝ) (j : ℕ) := primes (boundary L (j+1)) \ primes (boundary L j)

theorem boundary_one (hl : 0 < L) (j : ℕ) : 1 < boundary L j :=
  one_lt_exp_iff.mpr (by positivity)

theorem boundary_mono (hl : 0 < L) : StrictMono (boundary L) := by
  intro m n h
  unfold boundary
  exact exp_lt_exp.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) h) hl)

theorem mem_shell : p ∈ shell L j ↔ p.Prime ∧ 16^j * L < log p ∧ log p ≤ 16^(j+1) * L := by
  unfold shell boundary
  rw [Finset.mem_sdiff,primes_mem (exp_pos _).le,primes_mem (exp_pos _).le]
  by_cases hp : p.Prime
  · have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    simp only [hp,true_and,not_le,← Real.log_le_iff_le_exp hp']
    exact and_comm
  · simp [hp]

theorem prime_mesh {b : ℝ} (hb : 0 ≤ b) :
    |(∑ p ∈ primes (exp b), logWeight p) - b| ≤ 8 := by
  have he : primes (exp b) = ⌊exp b⌋₊.primesLE := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    ext p
    simp only [primes,mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [he]
  simpa [weightPrefix] using weight_mertens (one_le_exp_iff.mpr hb)

theorem mesh_window {s : Finset ℕ} {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    (hs : ∀ q ∈ s, q.Prime ∧ b < log q ∧ log q ≤ c) :
    (∑ q ∈ s, logWeight q) ≤ c-b+16 := by
  have hi : s ⊆ primes (exp c) \ primes (exp b) := by
    intro q hq
    obtain ⟨hp,hu,hv⟩ := hs q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hp.pos
    rw [Finset.mem_sdiff,primes_mem (exp_pos _).le,primes_mem (exp_pos _).le]
    exact ⟨⟨hp,(log_le_iff_le_exp hq').mp hv⟩,fun h =>
      not_le_of_gt ((lt_log_iff_exp_lt hq').mp hu) h.2⟩
  refine (sum_le_sum_of_subset_of_nonneg (f := logWeight) hi fun q hq _ =>
    (logWeight_range (mem_filter.mp (mem_sdiff.mp hq).1).2).1).trans ?_
  rw [sum_sdiff_eq_sub (primes_mono (exp_le_exp.mpr hbc))]
  linarith [(abs_le.mp (prime_mesh hb)).1,(abs_le.mp (prime_mesh (hb.trans hbc))).2]

theorem shell_cost {s : Finset ℕ} (h : s ⊆ shell L j)
    (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1 / (p:ℝ)) (hl : 0 < L) :
    16^j * L * (∑ p ∈ s, ‖a p‖) ≤ ∑ p ∈ s, logWeight p := by
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',hlo,_⟩ := mem_shell.mp (h hp)
  exact (mul_le_mul_of_nonneg_left (ha p hp') (by positivity : 0 ≤ 16^j*L)).trans
    (by rw [← mul_div_assoc,mul_one]; exact div_le_div_of_nonneg_right hlo.le (by positivity))

theorem shell_mass (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1 / (p:ℝ)) (hl : 0 < L) (j : ℕ) :
    (∑ p ∈ shell L j, ‖a p‖) ≤ 32 := by
  have hp : 0 < 16^j*L := by positivity
  apply le_of_mul_le_mul_left _ hp
  refine (shell_cost (j:=j) (Subset.refl _) ha hl).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (f := logWeight)
    (sdiff_subset : shell L j ⊆ primes (boundary L (j+1)))
    fun _ h _ => (logWeight_range (mem_filter.mp h).2).1).trans ?_
  refine (log_prime_budget (boundary_one hl (j+1)).le).trans_eq ?_
  rw [boundary,log_exp,pow_succ]
  ring

theorem shell_near (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1 / (p:ℝ))
    (hl : 1 ≤ L) (j : ℕ) (hp : p ∈ shell L j) :
    (∑ q ∈ shell L j with |freq L p - freq L q| < 4^j, ‖a q‖) ≤ 18/4^j := by
  let T := (4:ℝ)^j
  have ht : 1 ≤ T := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
  have ht' := zero_lt_one.trans_le ht
  have hl' := zero_lt_one.trans_le hl
  have he : (16:ℝ)^j = T*T := by unfold T; rw [←mul_pow]; norm_num
  have hp' : T ≤ freq L p := by
    rw [freq,le_div_iff₀ hl']
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hl'.le) (mem_shell.mp hp).2.1.le
    rw [he]
    exact le_mul_of_one_le_right ht'.le ht
  let s := (shell L j).filter fun q => |freq L p - freq L q| < T
  have hi : s ⊆ shell L j := filter_subset _ _
  have hw : ∀ q ∈ s, q.Prime ∧ (freq L p - T)*L < log q ∧ log q ≤ (freq L p + T)*L := by
    intro q hq
    obtain ⟨hu,hv⟩ := abs_lt.mp (mem_filter.mp hq).2
    refine ⟨(mem_shell.mp (hi hq)).1,(lt_div_iff₀ hl').mp ?_, (div_le_iff₀ hl').mp ?_⟩
    · change freq L p - T < freq L q
      linarith
    · change freq L q ≤ freq L p + T
      linarith
  have hsmall := mesh_window (mul_nonneg (sub_nonneg.mpr hp') hl'.le)
    (mul_le_mul_of_nonneg_right (by linarith : freq L p - T ≤ freq L p + T) hl'.le) hw
  refine le_of_mul_le_mul_left ((shell_cost hi ha hl').trans (hsmall.trans ?_))
    (by positivity : 0 < 16^j * L)
  change (freq L p + T)*L - (freq L p - T)*L + 16 ≤ 16^j * L * (18/T)
  rw [he]
  have eq : T*T * L * (18/T) = 18 * (T*L) := by field_simp
  rw [eq]
  nlinarith only [one_le_mul_of_one_le_of_one_le ht hl]

/-- One choice controls the sum of the absolute shell contributions
for every number of complete shells. -/
theorem prime_blocks (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1 / (p:ℝ)) (hl : 1 ≤ L) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∀ n : ℕ,
      (∑ j ∈ range n, ‖block (shell L j) a (freq L) u‖) ≤ 2625 := by
  have he (j : ℕ) :
      (∫ u in (0:ℝ)..1, ‖block (shell L j) a (freq L) u‖^2) ≤ 2624 / 4^j := by
    exact (energy (shell_mass ha (zero_lt_one.trans_le hl) j) (by norm_num : (0:ℝ) ≤ 18)
      (by positivity : (0:ℝ) < 4^j) (fun _ hp => shell_near ha hl j hp)).trans_eq
      (by norm_num)
  rw [show (2625:ℝ) = 2624+1 by norm_num]
  exact simultaneous (by norm_num : (0:ℝ) ≤ 2624) (fun j => continuous_block _ _ _) he

theorem shell_sum (hl : 0 < L) (a : ℕ → ℂ) (u : ℝ) (n : ℕ) :
    block (primes (boundary L n) \ primes (exp L)) a (freq L) u =
      ∑ j ∈ range n, block (shell L j) a (freq L) u := by
  have h0 : boundary L 0 = exp L := by simp [boundary]
  rw [←h0]
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [sum_range_succ,←ih]
    unfold block shell
    rw [sum_sdiff_eq_sub (primes_mono ((boundary_mono hl).monotone (Nat.zero_le _))),
      sum_sdiff_eq_sub (primes_mono ((boundary_mono hl).monotone (Nat.zero_le _))),
      sum_sdiff_eq_sub (primes_mono ((boundary_mono hl).monotone (Nat.le_succ n)))]
    abel

theorem band_choice (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1 / (p:ℝ)) (hl : 1 ≤ L) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∀ Z : ℝ, exp L ≤ Z →
      ‖block (primes Z \ primes (exp L)) a (freq L) u‖ ≤ 2657 := by
  obtain ⟨u,hu,hb⟩ := prime_blocks ha hl
  refine ⟨u,hu,fun Z hz => ?_⟩
  have hl' := zero_lt_one.trans_le hl
  have h0 : boundary L 0 ≤ Z := by simpa [boundary]
  have ht : Tendsto (boundary L) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 16)).atTop_mul_const hl')
  obtain ⟨n,hlo,hhi⟩ : ∃ n, boundary L n ≤ Z ∧ Z < boundary L (n+1) := by
    have h : ∃ n, Z < boundary L n := (ht.eventually (eventually_gt_atTop Z)).exists
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 from
      fun h' => (Nat.find_spec h).not_ge (h'.symm ▸ h0))
    exact ⟨n,le_of_not_gt (Nat.find_min h (by omega)),by rw [←Nat.succ_eq_add_one,←hn]; exact Nat.find_spec h⟩
  have he : exp L ≤ boundary L n := by
    simpa [boundary] using (boundary_mono hl').monotone (Nat.zero_le n)
  have hm : primes Z \ primes (boundary L n) ⊆ shell L n := by
    intro p hp
    obtain ⟨hx,hy⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨primes_mono hhi.le hx,hy⟩
  have heq : block (primes Z \ primes (exp L)) a (freq L) u =
      block (primes (boundary L n) \ primes (exp L)) a (freq L) u +
        block (primes Z \ primes (boundary L n)) a (freq L) u := by
    unfold block
    rw [sum_sdiff_eq_sub (primes_mono hz),sum_sdiff_eq_sub (primes_mono he),
      sum_sdiff_eq_sub (primes_mono hlo)]
    abel
  rw [heq,shell_sum hl']
  refine (norm_add_le ..).trans ?_
  have hfirst := (norm_sum_le ..).trans (hb n)
  have hlast : ‖block (primes Z \ primes (boundary L n)) a (freq L) u‖ ≤ 32 := by
    unfold block
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul,wave_norm,mul_one]
    exact (sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => norm_nonneg _).trans
      (shell_mass ha hl' n)
  linarith

end
end AffineElliott.Frequency
end
