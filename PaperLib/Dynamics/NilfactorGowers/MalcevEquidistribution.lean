/- Adapted from google-deepmind/formal-papers 6fbdced1 (Apache-2.0) for Lean 4.37.0-rc2. See NOTICE. -/
module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Binomial
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # Circle phase polynomials and smoothness norms -/
@[expose] public section
open Filter MeasureTheory Metric Set Topology
namespace AddCircle

private lemma mk_one_eq_mk_iff {a b : ℝ} :
    (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b ↔
      ∃ m : ℤ, a - b = (m : ℝ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem]; simp [AddSubgroup.mem_zmultiples_iff, eq_comm]

private lemma norm_mk_one_le_abs (r : ℝ) :
    ‖(QuotientAddGroup.mk r : AddCircle (1 : ℝ))‖ ≤ |r| := by
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]; simpa using round_le r 0

private lemma exists_real_lift_lt_of_norm_lt {u : AddCircle (1 : ℝ)} {c : ℝ}
    (hu : ‖u‖ < c) : ∃ r : ℝ, QuotientAddGroup.mk r = u ∧ |r| < c := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one] at hu
  exact ⟨x - (round x : ℝ), mk_one_eq_mk_iff.mpr ⟨-round x, by push_cast; ring⟩, hu⟩

/-- Every $x \in \mathbb{R}$ differs from an integer $m$ by
$\pm \|x \bmod 1\|_{\mathbb{R}/\mathbb{Z}}$. -/
theorem exists_int_sign_mul_norm (x : ℝ) :
    ∃ (m : ℤ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      x - (m : ℝ) = ε * ‖(QuotientAddGroup.mk x : AddCircle (1 : ℝ))‖ := by
  have hnorm : ‖(QuotientAddGroup.mk x : AddCircle (1 : ℝ))‖ = |x - (round x : ℝ)| := by
    rw [AddCircle.norm_eq]; simp
  rcases le_or_gt 0 (x - (round x : ℝ)) with h | h
  · exact ⟨round x, 1, Or.inl rfl, by rw [one_mul, hnorm, abs_of_nonneg h]⟩
  · exact ⟨round x, -1, Or.inr rfl, by rw [neg_one_mul, hnorm, abs_of_neg h]; ring⟩

/-- Iterated unit forward difference $(\Delta_1^j P)(n)$ of $P : \mathbb{Z} \to
\mathbb{R}/\mathbb{Z}$. -/
def iterFwdDiff : ℕ → (ℤ → AddCircle (1 : ℝ)) → ℤ → AddCircle (1 : ℝ)
  | 0, P, n => P n
  | j + 1, P, n => iterFwdDiff j P (n + 1) - iterFwdDiff j P n

lemma iterFwdDiff_def (j : ℕ) (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j P n = match j with
      | 0 => P n | k + 1 => iterFwdDiff k P (n + 1) - iterFwdDiff k P n := by cases j <;> rfl

@[simp, grind =] theorem iterFwdDiff_zero (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff 0 P n = P n := rfl

@[simp, grind =] theorem iterFwdDiff_succ (j : ℕ) (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff (j + 1) P n = iterFwdDiff j P (n + 1) - iterFwdDiff j P n := rfl

/-- Binomial phase polynomial $P(n) = \sum_{j=0}^s \binom{n}{j}\alpha_j$ in
$\mathbb{R}/\mathbb{Z}$. -/
def binomPoly (s : ℕ) (α : ℕ → AddCircle (1 : ℝ)) (n : ℤ) : AddCircle (1 : ℝ) :=
  ∑ j ∈ Finset.range (s + 1), Ring.choose n j • α j

lemma binomPoly_def (s : ℕ) (α : ℕ → AddCircle (1 : ℝ)) (n : ℤ) :
    binomPoly s α n = ∑ j ∈ Finset.range (s + 1), Ring.choose n j • α j := rfl

@[simp, grind =] theorem binomPoly_zero_deg (α : ℕ → AddCircle (1 : ℝ)) (n : ℤ) :
    binomPoly 0 α n = α 0 := by simp [binomPoly_def]

@[simp, grind =] theorem binomPoly_eval_zero (s : ℕ) (α : ℕ → AddCircle (1 : ℝ)) :
    binomPoly s α 0 = α 0 := by
  rw [binomPoly_def, Finset.sum_range_succ']; simp [Ring.choose_zero_succ]

/-- The $k$-th forward difference of a degree-$s$ binomial phase polynomial shifts the binomial
indices by $k$ for all $k \le s$. -/
theorem iterFwdDiff_binomPoly {s : ℕ} (α : ℕ → AddCircle (1 : ℝ)) :
    ∀ k ≤ s, ∀ n : ℤ,
      iterFwdDiff k (binomPoly s α) n = ∑ j ∈ Finset.Icc k s, Ring.choose n (j - k) • α j
  | 0, _, n => by
    simp only [iterFwdDiff_zero, binomPoly_def, Nat.sub_zero]
    rw [show Finset.range (s + 1) = Finset.Icc 0 s by ext j; simp]
  | k + 1, hks, n => by
    rw [iterFwdDiff_succ, iterFwdDiff_binomPoly α k (Nat.le_of_succ_le hks) (n + 1),
      iterFwdDiff_binomPoly α k (Nat.le_of_succ_le hks) n, ← Finset.sum_sub_distrib,
      show Finset.Icc k s = insert k (Finset.Icc (k + 1) s) by ext j; simp; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Ring.choose_zero_right, sub_self, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj := (Finset.mem_Icc.mp hj).1
    rw [show j - k = (j - (k + 1)) + 1 by omega, Ring.choose_succ_succ, add_smul,
      add_sub_cancel_right]

/-- Evaluating the $j$-th forward difference of `binomPoly s α` at $0$ recovers $\alpha_j$. -/
theorem iterFwdDiff_binomPoly_zero {s j : ℕ} (hj : j ≤ s) (α : ℕ → AddCircle (1 : ℝ)) :
    iterFwdDiff j (binomPoly s α) 0 = α j := by
  rw [iterFwdDiff_binomPoly α j hj 0,
    show Finset.Icc j s = insert j (Finset.Icc (j + 1) s) by ext m; simp; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, Ring.choose_zero_right, one_smul]
  rw [Finset.sum_eq_zero fun m hm ↦ ?_, add_zero]
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
    (by have := (Finset.mem_Icc.mp hm).1; omega : m - j ≠ 0)
  rw [hr, Ring.choose_zero_succ, zero_smul]

/-- Smoothness norm $\|P\|_{C^\infty[N]} = \max_{1 \le j \le s} N^j
\|(\Delta_1^j P)(0)\|_{\mathbb{R}/\mathbb{Z}}$ of $P : \mathbb{Z} \to \mathbb{R}/\mathbb{Z}$. -/
noncomputable def smoothnessNorm (s N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) : ℝ :=
  (Finset.Icc 1 s).fold max 0 fun j ↦ (N : ℝ) ^ j * ‖iterFwdDiff j P 0‖

lemma smoothnessNorm_def (s N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N P =
      (Finset.Icc 1 s).fold max 0 fun j ↦ (N : ℝ) ^ j * ‖iterFwdDiff j P 0‖ := rfl

@[simp, grind =] theorem smoothnessNorm_zero_deg (N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm 0 N P = 0 := by simp [smoothnessNorm_def]

/-- Exact smoothness norm formula $\|P\|_{C^\infty[N]} = \max_{1 \le j \le s}
N^j \|\alpha_j\|_{\mathbb{R}/\mathbb{Z}}$ for a binomial phase polynomial. -/
theorem smoothnessNorm_binomPoly (s N : ℕ) (α : ℕ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N (binomPoly s α) =
      (Finset.Icc 1 s).fold max 0 fun j ↦ (N : ℝ) ^ j * ‖α j‖ :=
  Finset.fold_congr fun _ hj ↦ by rw [iterFwdDiff_binomPoly_zero (Finset.mem_Icc.mp hj).2]

/-- An element $\beta \in \mathbb{R}/\mathbb{Z}$ is **irrational** if $q \cdot \beta \ne 0$ for
every nonzero integer $q \in \mathbb{Z}$. -/
def IsIrrational (β : AddCircle (1 : ℝ)) : Prop := ∀ q : ℤ, q ≠ 0 → q • β ≠ 0

@[simp, grind =] theorem isIrrational_iff (β : AddCircle (1 : ℝ)) :
    IsIrrational β ↔ ∀ q : ℤ, q ≠ 0 → q • β ≠ 0 := Iff.rfl

/-- `r : AddCircle (1 : ℝ)` is irrational in `AddCircle 1` iff $r \in \mathbb{R}$ is
irrational. -/
theorem isIrrational_mk_iff (r : ℝ) :
    IsIrrational (r : AddCircle (1 : ℝ)) ↔ Irrational r := by
  refine ⟨fun h ⟨x, hx⟩ ↦ h (x.den : ℤ) (Int.natCast_ne_zero.mpr x.pos.ne') ?_,
    fun hr q hq h0 ↦ ?_⟩
  · rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zero, mk_one_eq_mk_iff]
    exact ⟨x.num, by
      rw [sub_zero, zsmul_eq_mul, Int.cast_natCast, ← hx, Rat.cast_def]; field_simp [x.pos.ne']⟩
  · rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zero, mk_one_eq_mk_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hqr : (q : ℝ) * r = (m : ℝ) := by simpa [zsmul_eq_mul] using hm
    exact hr ⟨(m : ℚ) / (q : ℚ), by
      have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      push_cast; field_simp [hq']; linarith⟩

/-- **Dirichlet pigeonhole approximation on $\mathbb{R}/\mathbb{Z}$**: for every $\alpha \in
\mathbb{R}$ and $P \ge 1$, there exists $1 \le q \le P$ with $\|q\alpha\|_{\mathbb{R}/\mathbb{Z}}
\le 1/P$. -/
theorem dirichlet_approx (α : ℝ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ P ∧
      ‖(QuotientAddGroup.mk ((q : ℝ) * α) : AddCircle (1 : ℝ))‖ ≤ 1 / (P : ℝ) := by
  obtain ⟨q, hq0, hqP, hle⟩ := Real.exists_nat_abs_mul_sub_round_le α (by omega : 0 < P)
  refine ⟨q, hq0, hqP, ?_⟩
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]
  exact hle.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

end AddCircle
