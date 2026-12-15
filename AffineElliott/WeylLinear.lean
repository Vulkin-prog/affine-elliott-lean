module

public import AffineElliott.WeylLeading

/-! # Linear Weyl localization with an arbitrary periodic and a Lipschitz weight -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {I : Finset ℕ} {X L δ : ℝ} {P : ℕ} {f u : ℕ → ℂ} {p : Polynomial ℝ}

theorem shifted_boundary (hi : InScale X I) (hf : ∀ n, ‖f n‖ ≤ 1) (P : ℕ) :
    ‖∑ n ∈ I, (f (n+P) - f n)‖ ≤ 2*P := by
  let A := fun n => ∑ j ∈ range P, f (n+j)
  have hA (n) : ‖A n‖ ≤ P :=
    (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun _ _ => hf _).trans (by simp))
  have he (n) : f (n+P) - f n = A (n+1) - A n := by
    have h := sum_range_sub (fun j => f (n+j)) P
    simp only [add_zero] at h
    rw [← h,sum_sub_distrib]
    simp only [A,add_right_comm n 1,add_assoc]
  simp_rw [he]
  exact telescopic_bound hi hA (Nat.cast_nonneg _)

theorem trim_norm (hi : InScale X I) {U : ℝ} (hx : 1 ≤ X) (hU : 0 ≤ U)
    (hf : ∀ n, ‖f n‖ ≤ 2) (P : ℕ) (hh : ∀ n ∈ overlap I P, ‖f n‖ ≤ U) :
    ‖∑ n ∈ I, f n‖ ≤ 2*X*U + 2*P := by
  have h := trim_sum hi P (fun n => ‖f n‖/2) (fun n => by linarith [hf n])
  rw [← sum_div,← sum_div] at h
  have h' := sum_le_card_nsmul _ _ U hh
  rw [nsmul_eq_mul] at h'
  apply (norm_sum_le _ _).trans
  linarith only [h,h'.trans (mul_le_mul_of_nonneg_right ((hi.overlap P).card_le hx) hU)]

theorem linear_chord (hi : InScale X I) (hx : 1 ≤ X)
    (hu : WeylWeight I X P L u) (hL : 0 ≤ L) (hp : p.natDegree ≤ 1) :
    ‖turn (P*p.coeff 1) - 1‖ * ‖∑ n ∈ I, polyTwist u p n‖ ≤ 2*L*P+4*P := by
  let F := polyTwist u p
  let z := turn (P*p.coeff 1)
  let E := fun n => z*F n - F (n+P)
  have hf : ∀ n, ‖F n‖ ≤ 1 := polyTwist_bound hu.bound p
  have he : ∀ n, ‖E n‖ ≤ 2 := by
    intro n
    apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖z‖ = 1 from turn_norm _,one_mul]
    linarith [hf n,hf (n+P)]
  have hx₀ := zero_lt_one.trans_le hx
  have he' (n : ℕ) (hn : n ∈ overlap I P) : ‖E n‖ ≤ L/X*P := by
    obtain ⟨hw,hv⟩ := mem_filter.mp hn
    obtain ⟨w,v,h₁,h₂,rfl⟩ := hu
    have hh := h₂.2 _ hw _ hv (Nat.le_add_right _ _)
    rw [Nat.cast_add,add_sub_cancel_left] at hh
    change ‖turn (P*p.coeff 1) * (w n * v n * turn (p.eval n)) -
      w (n+P) * v (n+P) * turn (p.eval (↑(n+P:ℕ)))‖ ≤ _
    rw [h₁.1,Nat.cast_add,polyStep_linear hp,turn_add]
    rw [show turn (P*p.coeff 1) * (w n * v n * turn (p.eval n)) -
        w n * v (n+P) * (turn (p.eval n)*turn (P*p.coeff 1)) =
        w n * (v n - v (n+P)) * turn (p.eval n) * turn (P*p.coeff 1) by ring]
    rw [norm_mul,turn_norm,mul_one,norm_mul,turn_norm,mul_one,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁.2 n)).trans hh
  have h := trim_norm hi hx (by positivity : 0 ≤ L/X*P) he P he'
  rw [← norm_mul]
  have heq : (z-1) * (∑ n ∈ I, F n) =
      (∑ n ∈ I, E n) + ∑ n ∈ I, (F (n+P)-F n) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold E
    ring
  change ‖(z-1) * (∑ n ∈ I, F n)‖ ≤ _
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add h (shifted_boundary hi hf P)).trans_eq ?_)
  field_simp
  ring

theorem linear_inverse (hi : InScale X I) (hx : 1 ≤ X) (hδ : 0 < δ)
    (hu : WeylWeight I X P L u) (hL : 0 ≤ L) (hp : p.natDegree ≤ 1)
    (hb : δ*X ≤ ‖∑ n ∈ I, polyTwist u p n‖) :
    intGap (P*p.coeff 1) ≤ ((2*L*P+4*P)/(4*δ))/X := by
  have hx₀ := zero_lt_one.trans_le hx
  have h := (mul_le_mul (intGap_turn _) hb (by positivity)
    (norm_nonneg _)).trans (linear_chord hi hx hu hL hp)
  rw [le_div_iff₀ hx₀, le_div_iff₀ (by positivity)]
  linarith only [h]

end
end AffineElliott
end
