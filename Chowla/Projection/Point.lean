module

public import Chowla.Projection.Stability
public import Chowla.Waves.Plain
public import Mathlib.Analysis.Complex.Basic

/-! # Real projection of a modulated complex signal -/
@[expose] public noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace Chowla.Projection
open Levels Levels.Harmonic Ladder Law

/-- The real array as a signal for the harmonic tests. -/
@[instance_reducible] def realSignal (y : ℕ → ℝ) (hy : ∀ n, |y n| ≤ 1) : Signal where
  value := fun n => y n
  phase := fun p => if p = 0 then 1 else ↑(L p)
  bound n := by simpa using hy n
  unit p := by
    split
    · simp
    next h => simpa using abs_L_eq (Nat.pos_of_ne_zero h)

theorem real_at {y : ℕ → ℝ} (hy : ∀ n, |y n| ≤ 1) (n : ℕ) :
    @signalAt (realSignal y hy) n = (if n = 0 then 0 else (y n:ℂ)) := rfl

def read (s : Signal) (z : ℕ → ℂ) (n : ℕ) := (z n * @signalAt s n).re

variable {z : ℕ → ℂ} {W : Waves} {a : Word} {u h : ℕ}

lemma read_unit (s : Signal) (hz : ∀ n, ‖z n‖ = 1) (n : ℕ) : |read s z n| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,hz,one_mul]
  exact @signalAt_bound s _

lemma read_at (s : Signal) (hz : ∀ n, ‖z n‖ = 1) (n : ℕ) :
    @plain (realSignal (read s z) (read_unit s hz)) n = ↑(read s z n) := by
  change @signalAt (realSignal (read s z) (read_unit s hz)) n = _
  rw [real_at]
  split
  next he => simp [read, he,signalAt]
  rfl

lemma corr_peak (s : Signal) (ha : a ∈ W.atoms) (ho : On u h a) :
    ‖corr (@plain s) a (Ico u (u+h))‖ ≤ @peak s W u h := by
  refine le_csSup ?_ ⟨a,ha,ho,rfl⟩
  refine ⟨(h:ℝ),?_⟩
  rintro v ⟨g,hg,-,rfl⟩
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun n _ => ?_).trans (by simp)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound hg n)).trans (@signalAt_bound s n)

lemma frozen (s : Signal) (ha : a ∈ W.atoms) (ho : On u h a)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ‖∑ n ∈ Ico u (u+h), (((c * @signalAt s n).re:ℝ):ℂ) * conj (a n)‖ ≤
      @peak s W u h + @peak (mirror s) W u h := by
  let A := corr (@plain s) a (Ico u (u+h))
  let B := corr (@plain (mirror s)) a (Ico u (u+h))
  have e : (∑ n ∈ Ico u (u+h), (((c * @signalAt s n).re:ℝ):ℂ) * conj (a n)) =
      (c * A + conj c * B)/2 := by
    unfold A B corr
    rw [mul_sum,mul_sum,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun n _ => ?_
    simp only [plain,mirror_at]
    have hr (x : ℂ) : ((x.re:ℝ):ℂ) = (x+conj x)/2 := by
      rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
      apply Complex.ext <;> simp
      ring
    rw [hr,map_mul]; ring
  rw [e,norm_div,Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul, Complex.norm_conj,hc,one_mul,one_mul]
  exact add_le_add (corr_peak s ha ho) (corr_peak (mirror s) ha ho)

def drift (z : ℕ → ℂ) (u h : ℕ) : ℝ := ∑ n ∈ Ico u (u+h), ‖z n - z u‖

theorem projected_peak (s : Signal) (hz : ∀ n, ‖z n‖ = 1) (W : Waves) (u h : ℕ) :
    @peak (realSignal (read s z) (read_unit s hz)) W u h ≤
    @peak s W u h + @peak (mirror s) W u h + drift z u h := by
  refine csSup_le ⟨0,0,W.zero,fun n hn => (hn rfl).elim,by simp [corr]⟩ ?_
  rintro _ ⟨a,ha,ho,rfl⟩
  let g := fun n => (((z u * @signalAt s n).re:ℝ):ℂ) * conj (a n)
  have ht (x y : ℂ) : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    simpa using norm_add_le y (x-y)
  refine (ht _ (∑ n ∈ Ico u (u+h),g n)).trans
    (add_le_add (frozen s ha ho (hz u)) ?_)
  rw [corr,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun n _ => ?_)
  dsimp only [g]
  rw [read_at s hz n, read,← sub_mul,norm_mul,Complex.norm_conj,← Complex.ofReal_sub,
    ← Complex.sub_re,← sub_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (W.bound ha n)).trans
    ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (@signalAt_bound s n)

end Chowla.Projection
