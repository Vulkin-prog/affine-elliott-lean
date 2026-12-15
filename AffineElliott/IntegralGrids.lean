module

public import AffineElliott.Model
public import Chowla.PrimeTwist.ClearEval

/-! # Uniform approximation by rational polynomials modulo bounded errors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla.PrimeTwist.Spectrum
namespace FH
variable {ι κ : Type*} {s : ℕ} {H H' : ι → ℝ} {f g : ι → ℝ → ℝ}

/-- The denominator and the uniform error have a common bound even
when the orbit, the length and the coefficients vary. -/
def Gridded (s : ℕ) (H : ι → ℝ) (f : ι → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ i, ∃ (m : ℕ) (D : ℕ → ℤ), 0 < m ∧ (m:ℝ) ≤ C ∧
    ∀ t ∈ Set.Icc 0 (H i), |(m:ℝ)*f i t - rightEval s D t| ≤ C

theorem Gridded.congr (hf : Gridded s H f) (he : ∀ i t, f i t = g i t) : Gridded s H g :=
  (show f = g from funext fun i => funext (he i)) ▸ hf

theorem gridded_const (s : ℕ) (H : ι → ℝ) (c : ι → ℝ) :
    Gridded s H (fun i _ => c i) := by
  refine ⟨1,le_rfl,fun i => ⟨1,fun j => if j = 0 then ⌊c i⌋ else 0,one_pos,
    by simp,fun t _ => ?_⟩⟩
  have he : rightEval s (fun j => if j = 0 then ⌊c i⌋ else 0) t = ↑⌊c i⌋ := by
    rw [rightEval,coeffEval,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · simp
    intro b _ hb
    simp [hb]
  rw [he,Nat.cast_one,one_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (c i)]

theorem Gridded.add (hf : Gridded s H f) (hg : Gridded s H g) :
    Gridded s H (fun i t => f i t + g i t) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  have h0 := zero_le_one.trans hA
  have h1 := zero_le_one.trans hB
  refine ⟨A*B+B*A,by nlinarith,fun i => ?_⟩
  obtain ⟨m,D,hm,hm',he⟩ := hf i
  obtain ⟨n,E,hn,hn',he'⟩ := hg i
  refine ⟨m*n,fun j => D j * n + E j * m,by positivity,?_,fun t ht => ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hm' hn' (by positivity) h0).trans (le_add_of_nonneg_right (by positivity))
  have h : rightEval s (fun j => D j * n + E j * m) t =
      rightEval s D t * n + rightEval s E t * m := by
    simp only [rightEval,coeffEval,sum_mul,← sum_add_distrib,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    exact sum_congr rfl fun j _ => by ring
  rw [h,Nat.cast_mul,show (m:ℝ)*n*(f i t+g i t) - (rightEval s D t*n + rightEval s E t*m) =
    ((m:ℝ)*f i t - rightEval s D t)*n + ((n:ℝ)*g i t - rightEval s E t)*m by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact add_le_add (mul_le_mul (he t ht) hn' (by positivity) h0)
    (mul_le_mul (he' t ht) hm' (by positivity) h1)

theorem Gridded.integral (hf : Gridded s H f) (a : ℤ) :
    Gridded s H (fun i t => (a:ℝ)*f i t) := by
  obtain ⟨C,hC,hf⟩ := hf
  have h0 := zero_le_one.trans hC
  refine ⟨|(a:ℝ)| * C+C,hC.trans (le_add_of_nonneg_left (by positivity)),fun i => ?_⟩
  obtain ⟨m,D,hm,hm',he⟩ := hf i
  refine ⟨m,fun j => a*D j,hm,hm'.trans (le_add_of_nonneg_left (by positivity)),fun t ht => ?_⟩
  have h : rightEval s (fun j => a*D j) t = (a:ℝ)*rightEval s D t := by
    simp only [rightEval,coeffEval,mul_sum,Int.cast_mul,mul_assoc]
  rw [h,mul_left_comm,← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (he t ht) (abs_nonneg _)).trans (le_add_of_nonneg_right h0)

theorem Gridded.cancel (n : ℕ) (hn : 0 < n) (hf : Gridded s H (fun i t => (n:ℝ)*f i t)) :
    Gridded s H f := by
  obtain ⟨C,hC,hf⟩ := hf
  have h0 := zero_le_one.trans hC
  have ht : C ≤ C*n := le_mul_of_one_le_right h0 (by exact_mod_cast hn)
  refine ⟨C*n,hC.trans ht,fun i => ?_⟩
  obtain ⟨m,D,hm,hm',he⟩ := hf i
  refine ⟨m*n,D,by positivity,by rw [Nat.cast_mul];gcongr,fun t h => ?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact (he _ h).trans ht

theorem Gridded.dilate (hf : Gridded s H' f) (k : ℕ) (h : ∀ i, (k:ℝ)*H i ≤ H' i) :
    Gridded s H (fun i t => f i (k*t)) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,fun i => ?_⟩
  obtain ⟨m,D,hm,hm',he⟩ := hf i
  refine ⟨m,fun j => D j * (k:ℤ)^j,hm,hm',fun t ht => ?_⟩
  have h' : rightEval s (fun j => D j * (k:ℤ)^j) t = rightEval s D (k*t) := by
    simp only [rightEval,coeffEval,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow,mul_assoc]
  rw [h']
  exact he _ ⟨mul_nonneg (Nat.cast_nonneg _) ht.1,
    (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _)).trans (h i)⟩

theorem gridded_sum (A : Finset κ) {g : κ → ι → ℝ → ℝ}
    (h : ∀ k ∈ A, Gridded s H (g k)) :
    Gridded s H (fun i t => ∑ k ∈ A, g k i t) := by
  induction A using Finset.induction with
  | empty => simpa using gridded_const s H (fun _ => 0)
  | @insert k A hk ih =>
    simp only [sum_insert hk]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

end FH

end
end AffineElliott
end
