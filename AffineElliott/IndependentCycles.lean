module

public import AffineElliott.FiniteMean

/-! # Transferring finite products of periodic factors to affine samples -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M R S N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {F G : Fin k → ℕ → ℂ}

theorem independent_sample (ha : Forms a b)
    (hR : 0 < R) (hS : 0 < S) (hc : R.Coprime S)
    (hw : Weight R w) (hF : ∀ j, Weight R (F j)) (hG : ∀ j, Weight S (G j))
    (hN : formSize a b ≤ N) (hd : R*S ∣ N) :
    cycle R (periodicProduct R a b w F) * cycle S (periodicProduct S a b (fun _ => 1) G) =
    joint a b (fun j n => F j n * G j n) w (Ico N (N+N)) / N := by
  let f := periodicProduct R a b w F
  let g := periodicProduct S a b (fun _ => 1) G
  have hf : Function.Periodic f R := (product_disk hw hF a b).1
  have hg : Function.Periodic g S := (product_disk (Weight.unit S) hG a b).1
  have hey : Function.Periodic (fun n => f n * g n) (R*S) := by
    intro n
    simp only [periodic_enlarge hf (dvd_mul_right R S) n,periodic_enlarge hg (dvd_mul_left S R) n]
  have h₀ := lt_of_lt_of_le (formSize_pos a b) hN
  have he : joint a b (fun j n => F j n * G j n) w (Ico N (N+N)) =
      ∑ n ∈ Ico N (N+N), f n * g n := by
    refine sum_congr rfl fun n hn => ?_
    have hp (j) := (mem_Ioc.mp (lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N) n hn j)).1
    unfold f g
    rw [periodicProduct_eq hR (fun j => (hF j).1) _ hp,
      periodicProduct_eq hS (fun j => (hG j).1) _ hp,prod_mul_distrib,one_mul,mul_assoc]
  rw [he,cycle_Ico hey (Nat.mul_pos hR hS) _ hd,cycle_crt hR hS hc hf hg,
    mul_div_cancel_left₀ _ (by exact_mod_cast h₀.ne')]

theorem capWeight_bound {Q : ℕ} (hQ : 0 < Q) {f : ℕ → ℂ} (hf : Phase f) (J n : ℕ) :
    ‖capWeight Q J f n‖ ≤ 1 := (capWeight_disk hQ hf J 1).2 n

theorem two_factor_change {x y x' y' : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y'‖ ≤ 1) :
    ‖x*y-x'*y'‖ ≤ ‖x-x'‖ + ‖y-y'‖ := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (x*y') _).trans
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,add_comm]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hy)
    (mul_le_of_le_one_left (norm_nonneg _) hx)

theorem two_caps_loss {Q P : ℕ} (hQ : 0 < Q) (hP : 0 < P)
    {f g : ℕ → ℂ} (hf : BasedOn Q f) (hg : BasedOn P g) (J N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖capWeight Q J f n * capWeight P J g n - positivePart (fun n => f n*g n) n‖ ≤
      2*(2*(N:ℝ)/2^J) := by
  have hh := add_le_add (hf.loss hQ J N) (hg.loss hP J N)
  rw [← sum_add_distrib] at hh
  rw [two_mul]
  apply le_trans _ hh
  refine sum_le_sum fun n hn => ?_
  have hp := (mem_Ioc.mp hn).1
  simp only [positivePart,ite_eq_right hp.ne']
  exact two_factor_change (capWeight_bound hQ hf.1 J n) (hg.1.1.2.1 n hp)

theorem independent_cost (ha : Forms a b) (hM : 0 < M)
    (hR : 0 < R) (hS : 0 < S) (hc : (M*R).Coprime S)
    (hw : Weight M w) (hF : ∀ j, BasedOn R (F j)) (hG : ∀ j, BasedOn S (G j))
    (J : ℕ) (hN : formSize a b ≤ N) (hd : capPeriod M R J * capPeriod 1 S J ∣ N) :
    ‖blockAverage a b M R J w F * blockAverage a b 1 S J (fun _ => 1) G -
      dyadicAverage a b N w (fun j n => F j n * G j n)‖ ≤ 2*capCost a b J := by
  have ha₀ := (formSize_pos a b).trans_le hN
  have h₀ : (0:ℝ) < N := by positivity
  have he : (capPeriod M R J).Coprime (capPeriod 1 S J) := by
    obtain ⟨hx,hy⟩ := Nat.coprime_mul_iff_left.mp hc
    simp only [capPeriod,one_mul]
    exact (hx.mul_left (hy.pow_left _)).pow_right _
  let f := fun j n => capWeight R J (F j) n * capWeight S J (G j) n
  have hfn (j n) (_ : 0 < n) : ‖f j n‖ ≤ 1 := by
    unfold f
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (capWeight_bound hR (hF j).1 J _)).trans
      (capWeight_bound hS (hG j).1 J _)
  rw [blockAverage,blockAverage,independent_sample ha (capPeriod_pos hM hR J)
    (capPeriod_pos one_pos hS J) he (hw.enlarge (dvd_mul_right _ _))
    (fun j => capWeight_disk hR (hF j).1 _ _) (fun j => capWeight_disk hS (hG j).1 _ _)
    hN hd,dyadicAverage,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ h₀]
  have h := lin_in_scale ha (Nat.cast_le.mpr hN) (natural_scale N)
  rw [← Nat.cast_mul,Nat.floor_natCast] at h
  apply (joint_change ha hw h hfn (fun j n hn => by
    rw [positivePart,ite_eq_right hn.ne']
    exact ((hF j).1.mul (hG j).1).1.2.1 _ hn)).trans
  refine (sum_le_sum (fun j _ => two_caps_loss hR hS (hF j) (hG j) J (formSize a b*N))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,capCost,Nat.cast_mul]
  ring

end
end AffineElliott
end
