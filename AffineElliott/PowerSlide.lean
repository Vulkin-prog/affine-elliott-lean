module

public import AffineElliott.PhasePair
public import Chowla.MarkedArithmetic.Uniform

/-! # Sliding marked estimates with independent sensitivity and cost -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.MarkedArithmetic Chowla.Levels
open OAI.Erdos3
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {T d i M n k : ℕ} {p q P U H N L : ℝ}

/-- Keeping the two logarithmic parameters separate makes it possible to
work with a fixed high moment in a fixed degree. -/
structure Enough (d i n : ℕ) (P U H N L p q : ℝ) : Prop where
  ordered : p ≤ q
  gain : exp (5*(↑(2^(d+1):ℕ):ℝ)*q) ≤ P
  moment : ∃ T k : ℕ, Envelope T i n P U H N L p ∧ 2^(d+1)+k ≤ T ∧
    4*(↑(2^(d+1):ℕ):ℝ)*q ≤ p*k

theorem Enough.big (he : Enough d i n P U H N L p q) : 64 ≤ p := by
  obtain ⟨_,_,hw,_⟩ := he.moment
  exact hw.big

theorem Enough.minimal (he : Enough d i n P U H N L p q) : 1 ≤ P := by
  obtain ⟨_,_,hw,_⟩ := he.moment
  exact hw.PP

theorem slide (h : Data A P U H N)
    (he : Enough d (Fintype.card ι) n P U H N L p q)
    (hM : P ≤ M) (hm : (M:ℝ) ≤ exp L)
    (a : ℤ) (f : ℕ → ℤ → ℂ) (hf : ∀ j ∈ range n, Responsive d M p q (f j)) :
    (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨hq,hP,T,k,e,hT,hk⟩ := he
  let R := 2^(d+1)
  have hM₀ : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (e.PP.trans hM))
  let _ : NeZero M := ⟨hM₀.ne'⟩
  have hpp : 8 ≤ p := by linarith only [e.big]
  have hR : 2 ≤ R := by
    unfold R
    rw [pow_succ]
    have : 1 ≤ 2^d := Nat.one_le_two_pow
    omega
  have hk' : R ≤ k := by
    have he : (R:ℝ)*p ≤ R*q := mul_le_mul_of_nonneg_left hq (by positivity)
    have hz : 0 ≤ (R:ℝ)*p := mul_nonneg (by positivity) (by linarith)
    have hk0 : 4*(R:ℝ)*q ≤ p*k := hk
    have hrk : (R:ℝ) ≤ k := le_of_mul_le_mul_left
      (by linarith only [he,hz,hk0]) (by linarith only [hpp] : 0 < p)
    exact_mod_cast hrk
  have h1 : 1 ≤ M := by exact_mod_cast e.PP.trans hM
  have h2 : (2:ℝ) ≤ exp q := by linarith only [hpp,hq,add_one_le_exp q]
  have hs : Scales M (2*M) R k p q :=
    ⟨hpp,hq,by omega,hk,by omega,by
      push_cast
      linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)]⟩
  have hA : 1 ≤ exp (p/2) := one_le_exp_iff.mpr (by linarith)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    (hf j hj).detected (v A (a+j)) _ (exp (-q)) hA (exp_pos _).le k
  apply (h.sliding le_rfl e.LL hm (by positivity) (by positivity)
    hs.rpos (exp_pos (-p/8)) a f hc).trans
  apply hs.recombine (Nat.cast_nonneg n) (e.second (by omega)) (e.high hT hR hk')
  have hv := e.cube (show R ≤ T by omega) (show 1 ≤ R by omega) hq hP
    (hM.trans (Nat.cast_le.mpr (show M ≤ 2*M by omega)))
  rw [show (R:ℝ) = (2:ℝ)^(d+1) by simp [R]] at hv
  simpa only [R,powerCost,cubeCost,Nat.cast_pow,Nat.cast_ofNat] using! hv

theorem slide_windows (h : Data A P U H N)
    (he' : Enough d (Fintype.card ι) n P U H N L p q)
    (hpM : P ≤ M) (hm : (M:ℝ) ≤ exp L)
    (a : ℕ) (f : ℕ → ℕ → ℂ) (hf : ∀ x ∈ Ico a (a+n), ResponseOn d M p q x (f x)) :
    (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f x (x+i)‖)
      ≤ 5*n*M*exp (-p/16) := by
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a+j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold ResponseOn at hs
  choose! g hg he using hs
  have hsum := slide h he' hpM hm a g hg
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  calc
    _ = (M:ℝ) * ∑ j ∈ range n, corr M (v A (a+j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5*n*exp (-p/16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

variable {S W : Finset ℕ} {Y Z : ℝ}

theorem slide_mark (h : BandBounds S P Y H) (j : ℕ)
    (he : Enough d j n P 2 H (2*Y) L p q)
    (hpM : P ≤ M) (hm : (M:ℝ) ≤ exp L)
    (a : ℕ) (f : ℕ → ℕ → ℂ) (hf : ∀ x ∈ Ico a (a+n), ResponseOn d M p q x (f x)) :
    (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
      ≤ 5*n*M*exp (-p/16) := by
  simpa only [Fintype.card_fin,ρ_repeat] using! slide_windows (h.repeat j)
    (d:=d) (q:=q) (p:=p) (n:=n) (L:=L) (by simpa) hpM hm a f hf

theorem slide_both (h : BandBounds S P Y H) (hw : BandBounds W P Z H)
    (hyz : Y ≤ Z) (hd : Disjoint S W) (j : ℕ)
    (he : Enough 1 (j+1) n P 2 H (2*Z) L p q)
    (hpM : P ≤ M) (hm : (M:ℝ) ≤ exp L) (hq : (factor 0:ℝ)*p ≤ q)
    (a : ℕ) : (∑ x ∈ Ico a (a+n), |∑ i ∈ range M,
      (Band.ν S j (x+i)*Band.mark W (x+i)-1)|) ≤ 5*n*M*exp (-p/16) := by
  have hp : 8 ≤ p := by linarith [he.big]
  have hM := Nat.cast_pos.mp (zero_lt_one.trans_le (he.minimal.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  have ht := slide_windows (h.pair hw hyz j 1) (M:=M) (n:=n) (p:=p) (q:=q) (L:=L) (d:=1)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ht
  have hh := ht he hpM hm a (fun _ _ => 1) (fun x _ => by
    obtain ⟨g,hg,he'⟩ := constant_response (M:=M) 0 hp x
    exact ⟨g,hg.mono hq,he'⟩)
  simpa only [ρ_joint h.prime hw.prime hd,mul_one,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] using! hh

end LastBlock

end
end AffineElliott
end
