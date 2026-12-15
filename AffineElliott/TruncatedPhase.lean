module

public import AffineElliott.FitMass
public import AffineElliott.CofactorDrift

/-! # Exact threshold factorizations of a phase -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {n p d : ℕ} {f g : ℕ → ℂ} {y z : ℝ}

def lowPart (z : ℝ) (f : ℕ → ℂ) (n : ℕ) := f (smooth z n)

def middlePart (z y : ℝ) (f : ℕ → ℂ) (n : ℕ) := f (smooth y (rough z n))

theorem smooth_one (y : ℝ) : smooth y 1 = 1 := by simp [smooth]

theorem rough_one (y : ℝ) : rough y 1 = 1 := by simp [rough]

theorem smooth_prime (y : ℝ) (hp : p.Prime) : smooth y p = if (p:ℝ) ≤ y then p else 1 := by
  by_cases h : (p:ℝ) ≤ y
  · rw [ite_eq_left h,smooth_of_le hp.pos h]
  simp [smooth,hp.primeFactors,h]

theorem rough_prime (y : ℝ) (hp : p.Prime) : rough y p = if y < (p:ℝ) then p else 1 := by
  by_cases h : y < (p:ℝ)
  · rw [ite_eq_left h,rough_of_large hp.pos (by rw [smooth_prime _ hp,ite_eq_right (not_le.mpr h)])]
  rw [ite_eq_right h,rough_of_small hp.pos (smooth_of_le hp.pos (le_of_not_gt h))]

theorem low_phase (z : ℝ) (hf : Phase f) : Phase (lowPart z f) := by
  have he (n : ℕ) (hn : 0 < n) : ‖lowPart z f n‖ = 1 := hf.2 _ (parts_pos z hn).1
  refine ⟨⟨by rw [lowPart,smooth_one,hf.1.1],fun n hn => (he n hn).le,?_⟩,he⟩
  intro n m hn hm
  simp only [lowPart,smooth_mul z hn hm,hf.1.2.2 _ _ (parts_pos z hn).1 (parts_pos z hm).1]

theorem middle_phase (z y : ℝ) (hf : Phase f) : Phase (middlePart z y f) := by
  have hg := low_phase y hf
  have he (n : ℕ) (hn : 0 < n) : ‖middlePart z y f n‖ = 1 := hg.2 _ (parts_pos z hn).2
  refine ⟨⟨by rw [middlePart,rough_one,smooth_one,hf.1.1],fun n hn => (he n hn).le,?_⟩,he⟩
  intro n m hn hm
  change lowPart y f (rough z (n*m)) = lowPart y f (rough z n) * lowPart y f (rough z m)
  rw [rough_mul z hn hm,hg.1.2.2 _ _ (parts_pos z hn).2 (parts_pos z hm).2]

theorem low_prime (hf : Phase f) (z : ℝ) (hp : p.Prime) :
    lowPart z f p = if (p:ℝ) ≤ z then f p else 1 := by
  rw [lowPart,smooth_prime _ hp]
  split <;> simp [hf.1.1]

theorem middle_prime (hf : Phase f) (z y : ℝ) (hp : p.Prime) :
    middlePart z y f p = if z < p ∧ (p:ℝ) ≤ y then f p else 1 := by
  rw [middlePart,rough_prime _ hp]
  split
  · rw [smooth_prime _ hp]
    split_ifs <;> first | rfl | exact hf.1.1 | tauto
  · rw [smooth_one,hf.1.1]
    split <;> tauto

theorem low_split (hf : Phase f) (hzy : z ≤ y) (hn : 0 < n) :
    f (smooth y n) = lowPart z f n * middlePart z y f n := by
  have h := (low_phase y hf).1.2.2 _ _ (parts_pos z hn).1 (parts_pos z hn).2
  rw [parts_mul _ hn] at h
  simp only [lowPart,smooth_smooth y z hn,min_eq_right hzy] at h
  exact h

/-- Insensitivity to all smooth factors, with no restriction on the cofactor. -/
def FlatOn (y : ℝ) (g : ℕ → ℂ) : Prop :=
  ∀ d, 0 < d → smooth y d = d → ∀ n, 0 < n → g (d*n) = g n

theorem observe_flat (hzy : z ≤ y) (g : ℕ → ℂ) : FlatOn z (observe y g) := by
  intro d hd he n hn
  have h : smooth y d = d := by
    have e := smooth_smooth y z hd
    rw [min_eq_right hzy,he] at e
    exact e
  simp [observe,rough_mul _ hd hn,rough_of_small hd h]

theorem middle_flat (f : ℕ → ℂ) (z y : ℝ) : FlatOn z (middlePart z y f) := by
  intro d hd he n hn
  simp [middlePart,rough_mul z hd hn,rough_of_small hd he]

theorem smooth_of_support (hd : 0 < d) (hs : ∀ p ∈ d.primeFactors, (p:ℝ) ≤ y) :
    smooth y d = d := by
  unfold smooth
  rw [filter_eq_self.mpr hs]
  exact (Nat.prod_primeFactors_pow_factorization hd.ne').symm

theorem flat_convolution (hf : Phase f) (hs : ∀ p : ℕ, p.Prime → y < p → f p = 1)
    (hg : FlatOn y g) : Convolves (diffCoeff f) g (fun n => f n * g n) := by
  intro n hn
  change f n * g n = _
  rw [← diff_sum f hn,sum_mul]
  refine sum_congr rfl fun d hd => ?_
  by_cases he : diffCoeff f d = 0
  · rw [he,zero_mul,zero_mul]
  have h := Nat.pos_of_mem_divisors hd
  have hr := (Nat.mem_divisors.mp hd).1
  have hd' : smooth y d = d := smooth_of_support h fun p hp =>
    le_of_not_gt fun hl => diff_support hf h he hp (hs p (Nat.mem_primeFactors.mp hp).1 hl)
  have k := hg d h hd' (n/d) (Nat.div_pos (Nat.le_of_dvd hn hr) h)
  rw [Nat.mul_div_cancel' hr] at k
  rw [k]

end
end AffineElliott
end
