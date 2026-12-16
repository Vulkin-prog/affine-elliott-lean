module

public import AffineElliott.PhaseCut
public import Chowla.MarkedGraph.Abelian

/-! # Detection of a restricted pair with independent periodic weights -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.MarkedGraph Chowla.Levels Chowla.Sieve
open OAI.Erdos3
variable {R p q B : ℝ} {s M a b x h : ℕ} {u v : ℤ → ℂ} {f g : Word}

private lemma periodic_val {ψ : ℕ → ℂ} {m : ℕ} [NeZero m] (h : Function.Periodic ψ m)
    (n : ℕ) : ψ (n:ZMod m).val = ψ n := by
  rw [ZMod.val_natCast]
  have hs := h.nat_mul (n/m) (n%m)
  change ψ (n%m + (n/m)*m) = ψ (n%m) at hs
  rw [Nat.mul_comm (n/m),Nat.mod_add_div] at hs
  exact hs.symm

def AllCuts (s M : ℕ) (p q : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ {l r : ℕ}, l ≤ r → r ≤ M →
    Responsive (s+1) M p q (fun n => u n * finiteIndicator (Ico (l:ℤ) (r:ℤ)) n)

theorem pair_cuts [NeZero M] (hf : Piece R u f) (hg : Piece R v g)
    (hw : AllCuts s M p q (productWord u v a b x)) (hr : R^2 ≤ exp B) :
    ResponseOn (s+1) M p (q+B) x (pair f g a b) := by
  obtain ⟨l,r,m,hm,hR,ψ,hper,hbound,he⟩ := hf
  obtain ⟨l',r',m',hm',hR',φ,hper',hbound',he'⟩ := hg
  let S (i : ℕ) := b*x + b*i ∈ Ico l r ∧ a*x+a*i ∈ Ico l' r'
  have hc (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hi : S i) (hk : S k) : S j := by
    have h₁ := Nat.mul_le_mul_left a hij
    have h₂ := Nat.mul_le_mul_left a hjk
    have h₃ := Nat.mul_le_mul_left b hij
    have h₄ := Nat.mul_le_mul_left b hjk
    simp only [S,mem_Ico] at hi hk ⊢
    omega
  obtain ⟨l₀,r₀,hl,hr₀,hcut⟩ := Abelian.clip M S hc
  let ψ₀ (n : ℕ) := star (ψ (b*x+b*n)) * φ (a*x+a*n)
  have hp : Function.Periodic ψ₀ (m*m') := by
    have h₁ := Abelian.periodic_multiple (Abelian.periodic_affine hper (b*x) b)
      (dvd_mul_right m m')
    have h₂ := Abelian.periodic_multiple (Abelian.periodic_affine hper' (a*x) a)
      (dvd_mul_left m' m)
    exact fun n => congrArg₂ (· * ·) (congrArg star (h₁ n)) (h₂ n)
  have hψ (i : ℕ) : ‖ψ₀ i‖ ≤ 1 := by
    unfold ψ₀
    rw [norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hbound _)).trans (hbound' _)
  let _ : NeZero (m*m') := ⟨(Nat.mul_pos hm hm').ne'⟩
  let w (z : ZMod (m*m')) := ψ₀ z.val
  have hsum : (∑ z, ‖w z‖) ≤ exp B := by
    refine (sum_le_sum (fun z _ => hψ z.val)).trans ?_
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,Nat.cast_mul]
    exact (mul_le_mul hR hR' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hR)).trans
      (by rwa [← sq])
  let u₀ (n : ℤ) := productWord u v a b x n * finiteIndicator (Ico (l₀:ℤ) r₀) n *
    w (n:ZMod (m*m'))
  refine ⟨u₀,(hw hl hr₀).periodic w (fun z => hψ z.val) hsum,?_⟩
  intro i hi
  have hi' : (i:ℤ) ∈ Ico (l₀:ℤ) r₀ ↔ S i := by
    rw [show ((i:ℤ) ∈ Ico (l₀:ℤ) r₀) ↔ i ∈ Ico l₀ r₀ by simp,
      hcut,and_iff_right (mem_range.mp hi)]
  have hw' : w (↑(i:ℤ)) = ψ₀ i := by
    rw [Int.cast_natCast]
    exact periodic_val hp i
  unfold u₀
  rw [hw',pair,he,he',Nat.mul_add b,Nat.mul_add a]
  simp only [finiteIndicator,hi',S,productWord,ψ₀,Int.natCast_add,Int.natCast_mul,
    add_comm ((b:ℤ)*(i:ℤ)),add_comm ((a:ℤ)*(i:ℤ)),starRingEnd_apply]
  split_ifs <;> simp_all only [star_zero,star_mul,star_star,mul_zero,zero_mul,mul_one,
    and_self,not_true_eq_false,not_false_eq_true,false_and,and_false]
  ring

open Polynomial (natDegree_sub_le eval_sub eval_comp eval_add eval_mul eval_C eval_X)
open scoped Polynomial

private def phase (P : ℝ[X]) (n : ℤ) : ℂ := ePhase (P.eval n)

private theorem polynomial_piece {P : ℝ[X]} {f : Word} {d h z : ℕ} {T : ℝ}
    (hf : Abelian.Test d h z T P f) :
    Piece T (phase P) f := by
  obtain ⟨l,r,m,_,_,_,hm,hb,ψ,hper,hunit,he⟩ := hf.data
  exact ⟨l,r,m,hm,hb,ψ,hper,hunit,fun i => by simpa [phase] using he i⟩

private theorem product_poly {P G : ℝ[X]} {d : ℕ} (hp : P.natDegree ≤ d)
    (hg : G.natDegree ≤ d) (q p x : ℕ) :
    ∃ F : ℝ[X], F.natDegree ≤ d ∧ productWord (phase P) (phase G) p q x = phase F := by
  let L (a : ℕ) : ℝ[X] := Polynomial.C (a:ℝ)*Polynomial.X + Polynomial.C ((a*x:ℕ):ℝ)
  refine ⟨G.comp (L p) - P.comp (L q), (natDegree_sub_le _ _).trans
    (max_le (Abelian.degree_affine hg _ _) (Abelian.degree_affine hp _ _)),?_⟩
  funext n
  simp only [phase,productWord,L,eval_sub,eval_comp,eval_add,eval_mul,eval_C,eval_X,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,ePhase_sub]
  rw [mul_comm]

theorem poly_pair [NeZero M] {F G : Polynomial ℝ} {y z : ℕ}
    (hf : Abelian.Test (s+1) h y R F f) (hg : Abelian.Test (s+1) h z R G g)
    (hp : 8 ≤ p) (hr : R^2 ≤ exp B) :
    ResponseOn (s+1) M p ((factor s:ℝ)*p+B) x (pair f g a b) := by
  apply pair_cuts (polynomial_piece hf) (polynomial_piece hg) _ hr
  obtain ⟨H,hH,he⟩ := product_poly hf.degree hg.degree b a x
  rw [he]
  exact fun hl hh => polynomial_cut hp H hH hl hh

end LastBlock

end
end AffineElliott
end
