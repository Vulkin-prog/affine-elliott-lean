module

public import AffineElliott.LocalGowers

/-! # A directional Cauchy–Schwarz inequality over arbitrary finite abelian groups -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
open scoped BigOperators

variable {H K Ω ι : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup K] [Fintype K]
    [AddCommGroup Ω] [Fintype Ω]

theorem direction_square (v : H →+ Ω) (B F : Ω → ℂ)
    (hB : ∀ x, ‖B x‖ ≤ 1) (ht : ∀ x t, B (x + v t) = B x) :
    ‖𝔼 x, B x * F x‖^2 ≤ 𝔼 t, (𝔼 x, F x * star (F (x + v t))).re := by
  let G := fun (t : H) (x : Ω) => F (x + v t)
  have h := finite_family_cauchy_schwarz_re B G hB
  rw [one_pow,one_mul] at h
  have e : (𝔼 x, B x * 𝔼 t, G t x) = 𝔼 x, B x * F x := by
    simp only [mul_expect]
    rw [Finset.expect_comm]
    exact (Finset.expect_congr rfl fun t _ =>
      Fintype.expect_equiv (Equiv.addRight (v t)) _ (fun x => B x * F x)
        (fun x => by simp [G,ht])).trans (Fintype.expect_const _)
  rw [e] at h
  refine h.trans_eq ?_
  rw [← expect_re]
  congr 1
  refine (Finset.expect_congr rfl ?_).trans (Fintype.expect_const _)
  intro t _
  symm
  refine Fintype.expect_equiv (Equiv.addLeft t) _ _ (fun u => ?_)
  symm
  refine Fintype.expect_equiv (Equiv.addRight (v t)) _ _ (fun x => ?_)
  change F (x + v t) * star (F (x + v (t + u))) = F (x + v t) * star (F (x + v t + v u))
  rw [map_add,add_assoc]

theorem expect_dyadic [Nonempty ι] [Fintype ι] (d : ℕ) (f : ι → ℝ) :
    (𝔼 i, f i) ^ (2^d) ≤ 𝔼 i, f i ^ (2^d) := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',pow_mul]
    simp only [pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (expect_square_le f) _).trans (ih _)

def directionalTest (S : Finset ι) (F : H → ℂ) (B : ι → H × K → ℂ) :=
  𝔼 x : H × K, F x.1 * ∏ i ∈ S, B i x

/-- Each factor is invariant under a direction projecting to the identity
in the first coordinate. Distinct directions need not be independent. -/
def Killable (S : Finset ι) (B : ι → H × K → ℂ) :=
  ∀ i ∈ S, (∀ x, ‖B i x‖ ≤ 1) ∧
    ∃ v : H →+ H × K, (∀ t, (v t).1 = t) ∧ ∀ x t, B i (x + v t) = B i x

omit [Fintype H] [Fintype K] in
theorem Killable.diff {S : Finset ι} {B : ι → H × K → ℂ} (h : Killable S B)
    (y : H × K) : Killable S (fun i => multiplicativeDerivative (B i) y) := by
  intro i hi
  obtain ⟨hb,v,hv,he⟩ := h i hi
  refine ⟨fun x => ?_,v,hv,fun x t => ?_⟩
  · simp only [multiplicativeDerivative,norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans (hb _)
  · simp only [multiplicativeDerivative,he,add_right_comm x (v t) y]

theorem directional_step {S : Finset ι} {i : ι} (hi : i ∉ S)
    (F : H → ℂ) {B : ι → H × K → ℂ} (h : Killable (insert i S) B) :
    ∃ v : H →+ H × K, ‖directionalTest (insert i S) F B‖^2 ≤
      𝔼 t, (directionalTest S (multiplicativeDerivative F t)
        (fun j => multiplicativeDerivative (B j) (v t))).re := by
  obtain ⟨hb,v,hv,he⟩ := h i (mem_insert_self ..)
  let G := fun x : H × K => F x.1 * ∏ j ∈ S, B j x
  refine ⟨v,?_⟩
  have e : directionalTest (insert i S) F B = 𝔼 x, B i x * G x := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [prod_insert hi]
    unfold G
    ring
  rw [e]
  refine (direction_square v _ _ hb he).trans_eq (Finset.expect_congr rfl fun t _ => ?_)
  apply congrArg Complex.re
  refine Finset.expect_congr rfl fun x _ => ?_
  simp only [G,star_mul,star_prod,multiplicativeDerivative,Prod.fst_add,hv,prod_mul_distrib]
  ring

theorem directional_power {S : Finset ι} (F : H → ℂ) {B : ι → H × K → ℂ}
    (h : Killable S B) :
    (directionalTest S F B).re ^ (2^(#S)) ≤ (gowersMoment (#S) F).re := by
  induction S using Finset.induction generalizing F B with
  | empty =>
    simp [directionalTest,gowersMoment,← univ_product_univ,expect_product]
  | @insert i S hi ih =>
    obtain ⟨v,hv⟩ := directional_step hi F h
    have h' : Killable S B := fun j hj => h j (mem_insert_of_mem hj)
    rw [card_insert_of_notMem hi,pow_succ',pow_mul,gowersMoment,expect_re]
    have hr := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (directionalTest (insert i S) F B)) 2
    rw [sq_abs] at hr
    apply (pow_le_pow_left₀ (sq_nonneg _) (hr.trans hv) _).trans
    exact (expect_dyadic _ _).trans (Finset.expect_le_expect fun t _ => ih _ (h'.diff _))

theorem directional_bound {S : Finset ι} {d : ℕ} (hs : #S = d+1)
    (F : H → ℂ) {B : ι → H × K → ℂ} (h : Killable S B) :
    ‖directionalTest S F B‖ ≤ gowersNorm (d+1) F := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < #S)
  rw [← insert_erase hi] at h ⊢
  obtain ⟨v,hv⟩ := directional_step (notMem_erase i S) F h
  have h' : Killable (S.erase i) B := fun j hj => h j (mem_insert_of_mem hj)
  have hd : #(S.erase i) = d := by rw [card_erase_of_mem hi,hs]; omega
  apply le_of_pow_le_pow_left₀ (show 2^(d+1) ≠ 0 by positivity) (gowersNorm_nonneg _ _)
  rw [gowersNorm_pow,pow_succ',pow_mul,gowersMoment,expect_re]
  apply (pow_le_pow_left₀ (sq_nonneg _) hv _).trans
  apply (expect_dyadic d _).trans
  exact Finset.expect_le_expect fun t _ => by
    simpa only [hd] using directional_power (multiplicativeDerivative F t) (h'.diff (v t))

end
end AffineElliott
end
