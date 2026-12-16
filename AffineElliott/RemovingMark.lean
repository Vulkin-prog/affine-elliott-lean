module

public import AffineElliott.DividedScore
public import AffineElliott.TerminalDyad
public import AffineElliott.PowerWindows

/-! # A terminal mean with one fewer prime mark -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal
open Chowla.Levels (Word)
open Chowla.Direct (Geometry)
variable {x : ℝ} {u p h v r l n : ℕ}

open Chowla.Levels.Band (F mark ν mass mark_mul F_succ)
open Chowla.MarkedGraph (score Supported)
variable {S U : Finset ℕ} {f : Word} {j : ℕ}

variable {D : Scene} {s m : ℕ} {q ε : ℝ}

def dividedScene (D : Scene) (p : ℕ) := { D with
  x := D.x / p
  h := dividedLength D.h p }

theorem peel_maximum (hs : ∀ p ∈ D.S, Nat.Prime p) (hne : D.S.Nonempty)
    (hd : Disjoint D.S D.U) (ha : @Chowla.Acts D.sig D.S)
    (hu : u ∈ starts D.x) (s m : ℕ) (q : ℝ) :
    maximum { D with j := D.j+1 } s m q u ≤ ∑ p ∈ D.S,
      (mass D.S)⁻¹ * maximum (dividedScene D p) s m q (dividedStart D.x p u) := by
  have hm := Chowla.Levels.Band.mass_pos hs hne
  refine csSup_le ⟨_,0,Or.inl rfl,rfl⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  have ht : ∀ p ∈ D.S, admissible s m (dividedLength D.h p) q (dividedStart D.x p u)
      (fun n => f (p*n)) := by
    intro p hp
    rcases hf with rfl|hf
    · exact Or.inl rfl
    exact Or.inr (divided_varies (hs p hp).pos hu hf)
  change ‖@score D.sig D.S D.U (D.j+1) D.h u f‖ ≤ _
  rw [peel_score (h:=D.h) (U:=D.U) (j:=D.j) D.sig hs (fun _ hx => (Chowla.Law.mem_primes.mp hx).2) hd ha hu
    (properties hf).1]
  refine (norm_sum_le ..).trans (sum_le_sum fun p hp => ?_)
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hm.le,
    show ‖@rot D.sig p‖ = 1 from D.sig.unit p,one_mul]
  exact mul_le_mul_of_nonneg_left (le_maximum (D:=dividedScene D p) (ht p hp))
    (by positivity)

theorem divided_charge (hp : 0 < p) (hh : p ≤ h) :
    (dividedLength h p:ℝ) ≤ 3*(h:ℝ)/p := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < p)).mpr
  exact_mod_cast (show dividedLength h p * p ≤ 3*h from by
    unfold dividedLength
    rw [add_mul]
    have := Nat.div_mul_le_self h p
    omega)

theorem divided_mean (hp : 0 < p) (hx : (p:ℝ) ≤ D.x) (hh : p ≤ D.h) (he : 0 ≤ ε)
    (hm : maximal (dividedScene D p) s m q ≤ ε) :
    ∑ u ∈ starts D.x, maximum (dividedScene D p) s m q (dividedStart D.x p u) ≤
      (1/(p:ℝ)) * (6*ε*(D.x*D.h)) := by
  have hp' : (0:ℝ) < p := by positivity
  have hx' := hp'.trans_le hx
  have hl : (0:ℝ) < dividedLength D.h p := by unfold dividedLength; positivity
  let f := maximum (dividedScene D p) s m q
  change (∑ v ∈ starts (D.x/p), f v) / (D.x/p * (dividedLength D.h p:ℝ)) ≤ ε at hm
  have hsum := (div_le_iff₀ (by positivity : 0 < D.x/p * (dividedLength D.h p:ℝ))).mp hm
  refine (divided_sum hp hx f (maximum_nonneg _ _ _ _)).trans ?_
  calc
    _ ≤ (2*(p:ℝ)) * (ε * (D.x/p * (3*(D.h:ℝ)/p))) := by
      refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (divided_charge hp hh) (by positivity)) he
    _ = _ := by field_simp; ring

theorem peel_mean (hs : ∀ p ∈ D.S, Nat.Prime p) (hne : D.S.Nonempty)
    (hd : Disjoint D.S D.U) (ha : @Chowla.Acts D.sig D.S)
    (hx : ∀ p ∈ D.S, (p:ℝ) ≤ D.x) (hh : ∀ p ∈ D.S, p ≤ D.h) (he : 0 ≤ ε)
    (hm : ∀ p ∈ D.S, maximal (dividedScene D p) s m q ≤ ε) :
    maximal { D with j := D.j+1 } s m q ≤ 6*ε := by
  obtain ⟨p,hp⟩ := hne
  have hp' := (hs p hp).pos
  have hx' : 0 < D.x := (show (0:ℝ) < p by positivity).trans_le (hx p hp)
  have hh' := hp'.trans_le (hh p hp)
  have hmass := Chowla.Levels.Band.mass_pos hs ⟨p,hp⟩
  apply (div_le_iff₀ (by positivity : 0 < D.x*(D.h:ℝ))).mpr
  apply (sum_le_sum fun u hu => peel_maximum hs ⟨p,hp⟩ hd ha hu s m q).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ D.S, (mass D.S)⁻¹ * (1/(r:ℝ) * (6*ε*(D.x*D.h))) := by
      refine sum_le_sum fun r hr => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (divided_mean (hs r hr).pos (hx r hr)
        (hh r hr) he (hm r hr)) (by positivity)
    _ = _ := by
      rw [← mul_sum,← sum_mul]
      exact inv_mul_cancel_left₀ hmass.ne' _

end LastBlock

end
end AffineElliott
end
