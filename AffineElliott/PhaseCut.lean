module

public import AffineElliott.ZeroStep
public import Chowla.MarkedGraph.Polynomial
public import Chowla.Direct.Cyclic

/-! # A linear logarithmic cost for the polynomial detector -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Direct Chowla.MarkedArithmetic Chowla.Sieve
open OAI.Erdos3
open scoped BigOperators
variable {s d M a b : ℕ} {p q : ℝ} {u v f : ℤ → ℂ}

/-- Bounded tests with a specified logarithmic cost q at sensitivity p. -/
def Responsive (d M : ℕ) (p q : ℝ) (f : ℤ → ℂ) : Prop :=
  (∀ x ∈ Ico 0 (M:ℤ), ‖f x‖ ≤ 1) ∧
  ∀ v : ℤ → ℂ, (∀ x ∈ Ico 0 (M:ℤ), ‖v x‖ ≤ 1) →
    exp (-p) ≤ ‖finiteCorrelation (Ico 0 (M:ℤ)) v f‖ →
    exp (-q) ≤ finiteSupportGowersNorm (d+1) (Ico 0 (M:ℤ)) v

def ResponseOn (d M : ℕ) (p q : ℝ) (x : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ g, Responsive d M p q g ∧ ∀ i ∈ range M, g i = star (f (x+i))

theorem Responsive.mono (hf : Responsive d M p q f) {q' : ℝ} (hle : q ≤ q') :
    Responsive d M p q' f :=
  ⟨hf.1,fun v hv hc => (exp_le_exp.mpr (neg_le_neg hle)).trans (hf.2 v hv hc)⟩

def factor (s : ℕ) := 4 * (2^(s+2)+1)

theorem cut_price (hp : 8 ≤ p) (s : ℕ) :
    exp (-((factor s:ℝ)*p)) ≤ (exp (-(p+1))/2)^(2^(s+2)+1)/4 := by
  have h₁ : exp (-(p+2)) ≤ exp (-(p+1))/2 := by
    rw [show -(p+2) = -(p+1)-1 by ring,exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (by linarith [add_one_le_exp 1])
  have h₂ : exp (-4) ≤ (1:ℝ)/4 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 4])
  calc
    _ ≤ exp (-(p+2))^(2^(s+2)+1) * exp (-4) := by
      rw [← exp_natCast_mul,← exp_add,exp_le_exp]
      unfold factor
      push_cast
      nlinarith [show (0:ℝ) ≤ 2^(s+2) by positivity]
    _ ≤ _ := by
      rw [div_eq_mul_one_div _ 4]
      exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le h₁ _) h₂ (exp_pos _).le (by positivity)

section
variable [NeZero M]
open Polynomial

theorem poly_gowers (F : Polynomial ℝ) (hF : F.natDegree ≤ d) (g : ZMod (2*M) → ℂ)
    (hg : ∀ x, M ≤ x.val → g x = 0) :
    ‖finiteCorrelation univ g (fun x => ePhase (F.eval x.val))‖ ≤ gowersNorm (d+1) g := by
  have hs := norm_expect_le_gowersNorm d
    (fun x : ZMod (2*M) => ePhase ((-F).eval x.val) * g x)
  rw [gowersNorm_polynomial le_rfl _ (by simpa using hF : (-F).natDegree ≤ d) g hg] at hs
  refine le_trans (le_of_eq (congrArg norm (expect_congr rfl fun x _ => ?_))) hs
  rw [eval_neg,← zero_sub,ePhase_sub,ePhase_zero,one_mul,mul_comm]

/-- Use the representative polynomial on just the occupied half of the
cyclic group. Arbitrary real coefficients are allowed. -/
theorem polynomial_cut (hp : 8 ≤ p) (F : Polynomial ℝ) (hF : F.natDegree ≤ s+1)
    (hab : a ≤ b) (hb : b ≤ M) :
    Responsive (s+1) M p ((factor s:ℝ)*p)
      (fun x => ePhase (F.eval x) * finiteIndicator (Ico (a:ℤ) (b:ℤ)) x) := by
  refine ⟨fun x _ => by rw [norm_mul,norm_ePhase,one_mul]; exact finiteIndicator_norm_le_one _ _,?_⟩
  intro v hv hc
  let Q := Ico 0 (M:ℤ)
  let I := cyclicInterval (a : ZMod (2*M)) (b-a)
  let φ := integerCyclicMap (2*M)
  let g := imageExtension φ Q v
  let z := fun y => g y * finiteIndicator I y
  have hQ : Q.Nonempty :=
    ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast NeZero.pos M⟩⟩
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums (2*M) 0 M (by omega)
  have hg (y : ZMod (2*M)) : ‖g y‖ ≤ 1 := imageExtension_norm_le_one φ Q v hφ.injOn hv y
  have hz (y : ZMod (2*M)) (hy : M ≤ y.val) : z y = 0 := by
    have he : g = padded (2*M) M v := (padded_eq_imageExtension le_rfl v).symm
    simp [z,he,padded,not_lt.mpr hy]
  have hlow : exp (-(p+1)) ≤ (M:ℝ)/((2*M:ℕ):ℝ)*exp (-p) := by
    have hM := NeZero.pos M
    rw [show -(p+1) = -p-1 by ring,exp_sub]
    push_cast
    field_simp
    linarith [add_one_le_exp 1]
  have hcut : exp (-(p+1)) ≤ gowersNorm (s+2) z := by
    apply le_trans _ (poly_gowers F hF z hz)
    have he := norm_padded_correlation (show M ≤ 2*M by omega) hab hb v
      (fun x => ePhase (F.eval x))
    simp only [Int.cast_natCast] at he
    exact hlow.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq he.symm)
  apply (cut_price hp s).trans
  exact (gowersNorm_transfer_cyclicInterval s g hg (a:ZMod (2*M)) (b-a)
    (exp_pos _) (exp_le_one_iff.mpr (by linarith)) hcut).trans
    (gowersNorm_imageExtension_le_finiteSupport (s+1) φ Q hQ hφ v)

end

theorem Responsive.periodic [NeZero M] (hf : Responsive (s+1) M p q f)
    {m : ℕ} [NeZero m] (w : ZMod m → ℂ) {B : ℝ}
    (hw : ∀ z, ‖w z‖ ≤ 1) (hb : (∑ z, ‖w z‖) ≤ exp B) :
    Responsive (s+1) M p (q+B) (fun x => f x * w (x:ZMod m)) := by
  constructor
  · intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hf.1 x hx)
  intro v hv hc
  let g : ℤ → ℂ := fun x => v x * star (w (x : ZMod m))
  have hg (x) (hx : x ∈ Ico 0 (M : ℤ)) : ‖g x‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hv x hx)
  have hdet := hf.2 g hg (by simpa only [g,finiteCorrelation,star_mul,mul_assoc] using hc)
  have hnorm := finiteSupportGowersNorm_mul_periodic s (fun j => star (w j)) v 0 M
  simp only [norm_star] at hnorm
  have hn : 0 ≤ finiteSupportGowersNorm (s + 2) (Ico 0 (M : ℤ)) v := by
    rw [finiteSupportGowersNorm_eq_restricted
      (integerInterval_reflectsPairSums (2 * M) 0 M (by omega))]
    exact restrictedGowersNorm_nonneg (s + 1) _ _
  rw [show -(q+B) = -q-B by ring,exp_sub,div_le_iff₀ (exp_pos _),mul_comm]
  exact hdet.trans (hnorm.trans (mul_le_mul_of_nonneg_right hb hn))

theorem Responsive.detected [NeZero M] (hf : Responsive d M p q f)
    (v : ℤ → ℂ) (A ε : ℝ) (hA : 1 ≤ A) (hε : 0 ≤ ε) (k : ℕ) :
    Detected d (2*M) M (2^(d+1)+k) (A * exp (-p) + ε^(2^(d+1)))
      (ε^(2^(d+1))*A^k) ((M:ℝ)/((2*M:ℕ):ℝ)*(A*exp (-q)-2*ε)) v f := by
  refine ⟨hf.1,fun hm hc => ?_⟩
  have hh := detector_of_moment d f v (k:=k) hA hε hf.1 hm hc hf.2
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh)
    (by positivity : 0 ≤ (M:ℝ)/((2*M:ℕ):ℝ))).trans (density_mul_norm_le_padded le_rfl d v)

theorem constant_response [NeZero M] (s : ℕ) (hp : 8 ≤ p) (x : ℕ) :
    ResponseOn (s+1) M p ((factor s:ℝ)*p) x (fun _ => 1) := by
  have hf := polynomial_cut hp (0 : Polynomial ℝ) (by simp : (0:Polynomial ℝ).natDegree ≤ s+1)
    (Nat.zero_le M) le_rfl
  refine ⟨_,hf,?_⟩
  intro i hi
  have hi' : (i:ℤ) ∈ Ico 0 (M:ℤ) :=
    mem_Ico.mpr ⟨by omega,by exact_mod_cast mem_range.mp hi⟩
  simp only [Polynomial.eval_zero,ePhase_zero,finiteIndicator,Int.natCast_zero,ite_eq_left hi',
    mul_one,star_one]

end LastBlock

end
end AffineElliott
end
