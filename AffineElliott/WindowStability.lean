module

public import AffineElliott.MarkSliding

/-! # Comparison of real and integral windows with the exact sliding normalization -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
namespace Rounding
open Chowla Chowla.Ladder Chowla.Levels.Band
open Chowla.Law (primes mem_primes)
variable {P U P' U' : Finset ℕ} {j m k a b N : ℕ} {f g : ℕ → ℝ} {A B : ℝ}

open Chowla.Terminal Chowla.MarkedGraph
open Chowla.Levels (Word)
variable {z T T' : ℝ} {h r u : ℕ}

theorem valid (k m r : ℕ) (ht : exp 1 ≤ T) : Valid r (Malcev.Test k m r T) := by
  obtain ⟨C,_,hc⟩ := Malcev.transfer k m
  exact fun u f hf => properties (Or.inr (hc r T u f ht hf))

theorem enlarge (k m : ℕ) (ht : 0 < T) (he : T ≤ T') (hr : h ≤ r)
    {w : Word} (hw : Malcev.Test k m h T u w) : Malcev.Test k m r T' u w := by
  obtain ⟨d,hd,L,hL,hA,e,hs,hc,P,F,hP,hb,hF,hR,l,b,q,hu,hl,hb',hq,hq',hψ⟩ := hw
  exact ⟨d,hd,L,hL,hA,e,hs,fun i j a => (hc i j a).trans (log_le_log ht he),P,F,hP,hb,
    fun y x => (hF y x).trans (mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ => abs_nonneg _)),
    hR,l,b,q,hu,hl,hb'.trans (Nat.add_le_add_left hr _),hq,hq'.trans he,hψ⟩

def localSup (σ : Signal) (P U : Finset ℕ) (j k m h : ℕ) (T : ℝ) (u : ℕ) :=
  sSup {x | ∃ w : Word, (w = 0 ∨ Malcev.Test k m h T u w) ∧ ‖@score σ P U j h u w‖ = x}

/-- The length in the denominator is the real length. Only the
endpoint of a block of integers uses the ceiling. -/
def sliding (σ : Signal) (z : ℝ) (P U : Finset ℕ) (j k m : ℕ) (H T : ℝ) :=
  (∑ u ∈ starts z, localSup σ P U j k m ⌈H⌉₊ T u)/(z*H)

theorem localSup_le (D : Scene) (P U : Finset ℕ) (k m u : ℕ)
    (ht : exp 1 ≤ T) (he : T ≤ T') (hr : h ≤ D.h) :
    localSup D.sig P U D.j k m h T u ≤ peak D (Malcev.Test k m D.h T') u +
      ∑ n ∈ Ico u (u+D.h), |joint P U D.j n - joint D.S D.U D.j n| := by
  refine csSup_le ⟨_,0,Or.inl rfl,rfl⟩ ?_
  rintro _ ⟨w,hw,rfl⟩
  have hh := (valid k m h ht).or_zero (D:=⟨D.sig,D.x,D.P,D.Q,h,P,D.j⟩) hw
  rw [score_extend D.sig P U D.j hh.1 hr]
  exact (score_change D.sig P U D.S D.U D.j D.h u hh.2).trans (add_le_add_left
    (le_peak (D:=D) (valid k m D.h (ht.trans he))
      (hw.imp_right (enlarge k m ((exp_pos _).trans_le ht) he hr))) _)

theorem sliding_le (D : Scene) (P U : Finset ℕ) (k m : ℕ) {H : ℝ}
    (hz : 1 ≤ D.x) (hH : 0 < H) (hr : H ≤ D.h) (hr' : (D.h:ℝ) ≤ D.x)
    (hr'' : (D.h:ℝ) ≤ B*H) (ht : exp 1 ≤ T) (he : T ≤ T')
    (hmean : Mean (fun n => joint P U D.j n - joint D.S D.U D.j n) A)
    (hav : average D (Malcev.Test k m D.h T') ≤ 1/T') :
    sliding D.sig D.x P U D.j k m H T ≤ B*(1/T'+4*A) := by
  have hx := zero_lt_one.trans_le hz
  have hrp := hH.trans_le hr
  have ht' := (exp_pos _).trans_le (ht.trans he)
  have hb := hmean.nonneg
  rw [average,div_le_iff₀ (by positivity)] at hav
  rw [sliding,div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun u _ => localSup_le D P U k m u ht he (Nat.ceil_le.mpr hr)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add hav (hmean.slide hz hr')).trans ?_
  calc
    _ = (1/T'+4*A)*D.x*D.h := by ring
    _ ≤ (1/T'+4*A)*D.x*(B*H) := mul_le_mul_of_nonneg_left hr'' (by positivity)
    _ = _ := by ring

end Rounding
end LastBlock

end
end AffineElliott
end
