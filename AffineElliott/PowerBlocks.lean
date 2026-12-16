module

public import AffineElliott.PowerGraph

/-! # Using the real-base Mellin bound on separated integer blocks -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Ladder Chowla.MarkedArithmetic Chowla.MarkedGraph
open Chowla.Levels (Word)
variable {D : Scene} {a b B C η : ℝ} {j i d s n : ℕ} {P U H N L : ℝ}
open Chowla.Levels.Band Chowla.Mellin
variable {K K' : ℝ} {k : ℕ}
def OnBlocks (D : Scene) (k : ℕ) (K : ℝ) : Prop :=
  ∀ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) →
    ∀ t : ℝ, |t| ≤ (D.X:ℝ)^k →
    ∀ (l r q : ℕ → ℕ) (ψ : ℕ → ℕ → ℂ),
    (∀ u ∈ V, u ≤ l u ∧ r u ≤ u+D.h) →
    (∀ u ∈ V, 0 < q u ∧ (q u:ℝ) ≤ K) →
    (∀ u ∈ V, Function.Periodic (ψ u) (q u)) →
    (∀ u ∈ V, ∀ n, ‖ψ u n‖ ≤ 1) →
    ∑ u ∈ V, ‖∑ n ∈ Ico (l u) (r u),
      (@F D.sig D.S (mark D.U) D.j n : ℂ) * ψ u n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤
      (D.X:ℝ) / K

theorem Sharp.blocks (h : Sharp D (2*(k:ℝ)) K') (hK : 0 < K) (hle : K ≤ K')
    (hx : 4 ≤ D.x) (hs : Scale D.X D.h D.Q) : OnBlocks D k K := by
  have hx' : 0 < D.x := by linarith
  have h₁ : D.x ≤ D.X := Nat.le_ceil _
  have h₂ : (D.X:ℝ) ≤ D.x+1 := (Nat.ceil_lt_add_one hx'.le).le
  have h₃ : 100*(D.h:ℝ) ≤ D.X := by exact_mod_cast hs.hx
  have h₄ : D.h ≤ D.X := by have := hs.hx;omega
  intro V hv t ht l r q ψ hl hq hψ hu
  have hv' : Windows V (fun i => Ico (l i) (r i)) D.x := by
    have hw := hv.windows h₄ hl
    refine ⟨hw.disjoint,hw.convex,?_⟩
    intro i hi n hn
    obtain ⟨hl',hr⟩ := hv.endpoints hi
    have ht' := hl i hi
    rw [mem_Ico] at hn
    have hb : (n:ℝ) ≤ 2*D.X + (D.h:ℝ) := by exact_mod_cast (show n ≤ 2*D.X+D.h by omega)
    exact ⟨h₁.trans (hw.bounds i hi n (mem_Ico.mpr hn)).1,by linarith⟩
  have hvol : (V.card:ℝ)*D.h ≤ 3*D.x := by
    have hc : (V.card:ℝ)*D.h ≤ 2*D.X := by exact_mod_cast hv.volume h₄
    linarith
  have ht' : |t| ≤ D.x^(2*(k:ℝ)) := by
    apply ht.trans
    rw [Real.rpow_mul hx'.le,Real.rpow_natCast,Real.rpow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith) _
  have hh := h t ht' V _ hv' hvol q ψ
    (fun u h' => ⟨(hq u h').1,(hq u h').2.trans hle⟩) hψ hu
  rw [outer_band D,tagged_eq D] at hh
  exact hh.trans ((div_le_div_of_nonneg_left hx'.le hK hle).trans (div_le_div_of_nonneg_right h₁ hK.le))

section
open Chowla.Lift (Edges Positions countEdges)
open Chowla.Lift.Poly (LipschitzConclusion Local)
open Chowla.Abelian (Test count_vertices frequency frequency_bound blocks_subset)
open scoped Polynomial
variable {D : Scene} {V : Finset ℕ} {k s : ℕ} {B M R : ℝ}
  {P : V → ℝ[X]} {f : V → Word} {E : Edges V}

theorem synchronized {J : ℝ} (hJ : 0 < J)
    (ha : Scale D.X D.h D.Q) (har : OnBlocks D s J) (hp : 0 < D.U.card)
    (hv : Blocks D.X D.h (fun x : V => x.val))
    (hf : ∀ i, Test k D.h i.val B (P i) (f i))
    (hlarge : ∀ i, D.Large B i.val (f i))
    (hpos : Positions E (fun x => position D.h x.val) D.U D.Y D.Q)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hfreq : 8*(M*R*D.Y^(k+1)) ≤ (D.X:ℝ)^s)
    (hloss : 100*B*M*(1+8*(M*R)) < J)
    (h : LipschitzConclusion E (fun x => position D.h x.val) P D.U k D.Y
      (100*D.h) R M) : False := by
  let _ : Signal := D.sig
  obtain ⟨S,b,T,he,hb,hbM,hT,hloc⟩ := h
  let W := S.image fun i => i.val
  have hsub : W ⊆ V := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact i.property
  have hc : D.Y/M ≤ W.card := by
    rw [show W.card = S.card from card_image_of_injective S Subtype.val_injective]
    exact count_vertices hp hpos he
  have hperiod : B*M ≤ J := by
    have h₁ := one_le_mul_of_one_le_of_one_le hM hR
    nlinarith only [hloss, h₁, one_le_mul_of_one_le_of_one_le hB hM,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ B*M by positivity)]
  have hdata : ∀ u ∈ W, ∃ (l r d : ℕ) (ψ : ℕ → ℂ),
      u ≤ l ∧ r ≤ u+D.h ∧ 0 < d ∧ (d:ℝ) ≤ J ∧
      Function.Periodic ψ d ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      (D.h:ℝ) ≤ B*(1+8*(M*R)) * ‖∑ n ∈ Ico l r,
        (F D.S (mark D.U) D.j n : ℂ) * ψ n * (n:ℂ)^(((frequency T):ℂ)*Complex.I)‖ := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hz := ha.xpos.trans_le (hv.extent i).1
    have hl : Local (P i) k b i.val (100*D.h) T (M*R) := by
      have h' := hloc i hi
      have h₁ : 0 < (D.h:ℝ) := ha.hpos
      change Local (P i) k b ((100*D.h:ℝ)*position D.h i.val) (100*D.h) T (M*R) at h'
      rw [position,mul_div_cancel₀ _ (by positivity : (100:ℝ)*D.h ≠ 0)] at h'
      exact h'
    obtain ⟨l,r,d,ψ,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
      (hf i).local_score hz ha.pos hb (by positivity) hl D.S D.U D.j
    refine ⟨l,r,d,ψ,h₁,h₂,h₃,(h₄.trans
      (mul_le_mul_of_nonneg_left hbM (by positivity))).trans hperiod,h₅,h₆,?_⟩
    rw [mul_assoc]
    exact (hlarge i).corr.trans (mul_le_mul_of_nonneg_left h₇ (by positivity))
  choose! l r q ψ h₁ h₂ h₃ h₄ h₅ h₆ h₇ using hdata
  have ht := (frequency_bound T).trans ((mul_le_mul_of_nonneg_left hT
    (by norm_num : (0:ℝ) ≤ 8)).trans hfreq)
  have hu := har W (blocks_subset (D := D) hv hsub) (frequency T) ht l r q ψ
    (fun u hu => ⟨h₁ u hu,h₂ u hu⟩) (fun u hu => ⟨h₃ u hu,h₄ u hu⟩) h₅ h₆
  have hl := sum_le_sum h₇
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hl
  have hn : 0 < (D.h:ℝ) := ha.hpos
  have hX : 0 < (D.X:ℝ) := by exact_mod_cast ha.xpos
  have hend : (D.X:ℝ)/(100*M) ≤ B*(1+8*(M*R))*(D.X/J) := by
    calc
      _ = D.Y/M*(D.h:ℝ) := by rw [Scene.Y,MarkedGraph.height,position];field_simp
      _ ≤ W.card*(D.h:ℝ) := mul_le_mul_of_nonneg_right hc hn.le
      _ ≤ _ := hl.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hJ] at hend
  linarith only [mul_lt_mul_of_pos_left hloss hX,hend]

end

end LastBlock

end
end AffineElliott
end
