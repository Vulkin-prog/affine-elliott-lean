module

public import AffineElliott.MarkStability

/-! # Prime bands with real endpoints, including the lower mass cutoff -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
namespace Rounding
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (mem_primes)
variable {P U P' U' : Finset ℕ} {j m k a b N : ℕ} {f g : ℕ → ℝ} {A B : ℝ}

variable {p q : ℝ}

def band (p : ℝ) := (Ico ⌈p⌉₊ ⌈2*p⌉₊).filter Nat.Prime

theorem mem_band {n : ℕ} : n ∈ band p ↔ (p ≤ n ∧ (n:ℝ) < 2*p) ∧ n.Prime := by
  rw [band,mem_filter,mem_Ico,Nat.ceil_le,Nat.lt_ceil]

theorem mono_mass (h : P ⊆ U) : mass P ≤ mass U :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

theorem mass_singleton (n : ℕ) : mass {n} = 1/(n:ℝ) := by simp [mass]

theorem band_diff (hp : 2 ≤ p) (hs : P ⊆ band p) :
    P \ Law.primes ⌊p⌋₊ ⊆ {2*⌊p⌋₊+1} := by
  have hp' : 2 ≤ ⌊p⌋₊ := Nat.le_floor (by norm_num;exact hp)
  intro n hn
  obtain ⟨h,h'⟩ := mem_sdiff.mp hn
  obtain ⟨⟨hl,hr⟩,ht⟩ := mem_band.mp (hs h)
  have hl' : ⌊p⌋₊ ≤ n := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ p)).trans hl
  have hr' : n < 2*(⌊p⌋₊+1) := by
    exact_mod_cast (show (n:ℝ) < 2*((⌊p⌋₊:ℝ)+1) by linarith [Nat.lt_floor_add_one p])
  have h₁ : ¬ n < 2*⌊p⌋₊ := fun h₁ => h' (mem_primes.mpr ⟨⟨hl',h₁⟩,ht⟩)
  have h₂ : n ≠ 2*⌊p⌋₊ := fun he => Nat.not_prime_of_mul_eq he.symm (by decide) (by omega) ht
  exact mem_singleton.mpr (by omega)

theorem fill (hp : 2 ≤ p) (hs : P ⊆ band p) (hm : A ≤ mass P)
    (hm' : A ≤ mass (Law.primes ⌊p⌋₊)) :
    ∃ P' ⊆ Law.primes ⌊p⌋₊, A ≤ mass P' ∧ drift P P' ≤ 2 / (⌊p⌋₊:ℝ) := by
  let a := ⌊p⌋₊
  let W := Law.primes a
  let V := P ∩ W
  have ha : 2 ≤ a := Nat.le_floor (by norm_num;exact hp)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hv : mass V + mass (P \ W) = mass P := sum_inter_add_sum_sdiff P W _
  have hd : mass (P \ W) ≤ 1/((2*a+1:ℕ):ℝ) :=
    (mono_mass (band_diff hp hs)).trans_eq (mass_singleton _)
  have hle : mass (P \ W) ≤ 1/(a:ℝ) :=
    hd.trans (one_div_le_one_div_of_le ha' (by exact_mod_cast (by omega : a ≤ 2*a+1)))
  have lower (S : Finset ℕ) (h : V ⊆ S) : mass (P \ S) ≤ 1/(a:ℝ) := by
    apply le_trans _ hle
    apply mono_mass
    intro i hi
    have hi' := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hi'.1,fun hiw => hi'.2 (h (mem_inter.mpr ⟨hi'.1,hiw⟩))⟩
  by_cases h : A ≤ mass V
  · refine ⟨V,inter_subset_right,h,?_⟩
    have he : V \ P = ∅ := sdiff_eq_empty_iff_subset.mpr inter_subset_left
    rw [drift,he,show mass ∅ = 0 by simp [mass],add_zero]
    exact (lower V (Subset.refl _)).trans (div_le_div_of_nonneg_right (by norm_num) ha'.le)
  have hw : ¬ W ⊆ V := fun hw => h (hm'.trans (mono_mass hw))
  obtain ⟨t,ht,ht'⟩ := not_subset.mp hw
  obtain ⟨⟨hl,hr⟩,htp⟩ := mem_primes.mp ht
  have ht'₀ : 0 < (t:ℝ) := by exact_mod_cast htp.pos
  have ht₁ := hd.trans (one_div_le_one_div_of_le ht'₀ (by exact_mod_cast (by omega : t ≤ 2*a+1)))
  have ht₂ : 1/(t:ℝ) ≤ 1/(a:ℝ) := one_div_le_one_div_of_le ha' (by exact_mod_cast hl)
  refine ⟨insert t V,insert_subset ht inter_subset_right,?_,?_⟩
  · rw [show mass (insert t V) = 1/(t:ℝ) + mass V by unfold mass;rw [sum_insert ht']]
    linarith
  have hsub : insert t V \ P ⊆ {t} := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact mem_singleton.mpr ((mem_insert.mp hi).resolve_right (fun h => hi' (mem_inter.mp h).1))
  have hle' := (mono_mass hsub).trans_eq (mass_singleton t)
  unfold drift
  exact (add_le_add (lower _ (subset_insert _ _)) (hle'.trans ht₂)).trans_eq
    (by change 1/(a:ℝ)+1/a = 2/a;ring)

theorem upper (hq : 1 ≤ q) :
    band q ⊆ Law.primes ⌈q⌉₊ ∧ drift (Law.primes ⌈q⌉₊) (band q) ≤ 1/(⌈q⌉₊:ℝ) := by
  have h (n : ℕ) (hn : n ∈ band q) : n ∈ Law.primes ⌈q⌉₊ := by
    obtain ⟨⟨hl,hr⟩,hp⟩ := mem_band.mp hn
    exact mem_primes.mpr ⟨⟨Nat.ceil_le.mpr hl,by
      exact_mod_cast (show (n:ℝ) < 2*(⌈q⌉₊:ℝ) by linarith [Nat.le_ceil q])⟩,hp⟩
  have hsub : band q ⊆ Law.primes ⌈q⌉₊ := fun {n} hn => h n hn
  refine ⟨hsub,?_⟩
  let b := ⌈q⌉₊
  have hb : 1 ≤ b := by exact_mod_cast hq.trans (Nat.le_ceil q)
  have hdiff : Law.primes b \ band q ⊆ {2*b-1} := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
    obtain ⟨⟨hl,hr⟩,hp⟩ := mem_primes.mp hn
    have hu : 2*q ≤ n := le_of_not_gt fun hu =>
      hn' (mem_band.mpr ⟨⟨Nat.ceil_le.mp hl,hu⟩,hp⟩)
    have hlt : 2*b < n+2 := by
      have hx : (b:ℝ) < q+1 := Nat.ceil_lt_add_one (by linarith)
      exact_mod_cast (show 2*(b:ℝ) < n+2 by linarith)
    exact mem_singleton.mpr (by omega)
  rw [drift,sdiff_eq_empty_iff_subset.mpr hsub,show mass ∅ = 0 by simp [mass],add_zero]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  exact ((mono_mass hdiff).trans_eq (mass_singleton _)).trans
    (one_div_le_one_div_of_le hb' (by exact_mod_cast (by omega : b ≤ 2*b-1)))

end Rounding
end LastBlock

end
end AffineElliott
end
