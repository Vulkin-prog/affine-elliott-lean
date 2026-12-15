module

public import AffineElliott.GridCancellation
public import AffineElliott.LogDecay

/-! # Tuning the shift grid by the total normalized moment -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X B Z T : ℝ} {P W H k d : ℕ}

theorem last_grid_step (hd : 0 < d) (hx : 0 < X) (hz : 0 < Z) (hb : Z ≤ B)
    (hH : 0 < H) (hP : 0 < P) (h : B * ((H:ℝ)*P)^d ≤ Z*X^d) :
    ∃ W : ℕ, 0 < W ∧ P ∣ W ∧ (↑(H*W):ℝ) ≤ X ∧
      B * ((H:ℝ)*W)^d ≤ Z*X^d ∧ Z*X^d ≤ B * (2*H*W:ℝ)^d := by
  let p (i : ℕ) := Z*X^d < B * ((H:ℝ)*P*i)^d
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have he : ∃ i, p i := by
    obtain ⟨i,hi⟩ := exists_nat_gt X
    have hu := hi.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg i) (hh.trans (le_mul_of_one_le_right (by positivity) hp)))
    exact ⟨i,(mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hu hx.le hd.ne') hz).trans_le
      (mul_le_mul_of_nonneg_right hb (by positivity))⟩
  have h₁ : 1 < Nat.find he := by
    by_contra! hu
    have hh' := Nat.find_spec he
    apply (not_le.mpr hh')
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (hz.le.trans hb)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast hu)
  let i := Nat.find he - 1
  have hi : 0 < i := by unfold i; omega
  have hi' := not_lt.mp (show ¬p i from Nat.find_min he (by unfold i; omega))
  have hu : B * ((H:ℝ)*↑(P*i))^d ≤ Z*X^d := by
    rw [Nat.cast_mul,← mul_assoc]
    exact hi'
  have hv : (↑(H*(P*i)):ℝ) ≤ X := by
    rw [Nat.cast_mul]
    exact le_of_pow_le_pow_left₀ hd.ne' hx.le (le_of_mul_le_mul_left
      (hu.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (hz.trans_le hb))
  refine ⟨P*i,Nat.mul_pos hP hi,dvd_mul_right _ _,hv,hu,?_⟩
  apply (le_of_lt (Nat.find_spec he)).trans
  apply mul_le_mul_of_nonneg_left _ (hz.le.trans hb)
  apply pow_le_pow_left₀ (by positivity)
  have hh' : (Nat.find he:ℝ) ≤ 2*i := by exact_mod_cast (show Nat.find he ≤ 2*i by unfold i; omega)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hh' (show 0 ≤ (H:ℝ)*P by positivity)).trans_eq (by ring)

/-- Budget for all possible products of the d nonzero shifts. -/
def spreadPower (d : ℕ) := (2^d+3)*d

def minPower (k d : ℕ) := 2*lossPower k + 2^d + 1

def switchPower (k d : ℕ) := spreadPower d + minPower k d

def requiredPower (k d : ℕ) := switchPower k d + 2^d + 3

theorem grid_size (ht : 2 ≤ T) (d : ℕ) :
    ∃ H : ℕ, 0 < H ∧ T^(2^d) ≤ H ∧ 2*(H:ℝ) ≤ T^(2^d+2) := by
  have ht₁ : 1 ≤ T := by linarith
  have h : 1 ≤ T^(2^d) := one_le_pow₀ ht₁
  have hp := zero_lt_one.trans_le h
  refine ⟨_,Nat.ceil_pos.mpr hp,Nat.le_ceil _,?_⟩
  rw [pow_add]
  have he := Nat.ceil_lt_add_one hp.le
  linarith [mul_le_mul_of_nonneg_left (show 4 ≤ T^2 by nlinarith) hp.le]

theorem grid_choice (hd : 0 < d) (hx : 0 < X) (ht : 2 ≤ T)
    (hP : 0 < P) (hp : (P:ℝ) ≤ T) (hb : T^(switchPower k d) ≤ B) (hu : B ≤ X^d) :
    ∃ H W : ℕ, 0 < W ∧ P ∣ W ∧ T^(2^d) ≤ H ∧ (↑(H*W):ℝ) ≤ X ∧
      ∀ r : ℝ, (W:ℝ)^d ≤ r → r ≤ ((H:ℝ)*W)^d →
        T^(minPower k d) ≤ B*r/X^d ∧ B*r/X^d ≤ T^(switchPower k d) := by
  have ht₁ : 1 ≤ T := by linarith
  have ht₀ := zero_lt_one.trans_le ht₁
  have hb₀ := (by positivity : 0 < T^(switchPower k d)).trans_le hb
  obtain ⟨H,hH,he,hc⟩ := grid_size ht d
  have hs : 2*(H:ℝ) ≤ T^(2^d+3) :=
    hc.trans (pow_le_pow_right₀ ht₁ (by omega))
  have hm : (H:ℝ)*P ≤ T^(2^d+3) := by
    rw [show 2^d+3=2^d+2+1 by omega,pow_succ]
    exact mul_le_mul (by linarith) hp (by positivity) (by positivity)
  have hg : ((H:ℝ)*P)^d ≤ T^(switchPower k d) := by
    apply (pow_le_pow_left₀ (by positivity) hm _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht₁ (Nat.le_add_right _ _)
  obtain ⟨W,hW,hPW,hHW,h₁,h₂⟩ := last_grid_step hd hx (by positivity) hb hH hP
    ((mul_le_mul hu hg (by positivity) (by positivity)).trans_eq (mul_comm _ _))
  refine ⟨H,W,hW,hPW,he,hHW,fun r hl hr => ⟨?_,?_⟩⟩
  · rw [le_div_iff₀ (by positivity)]
    have h₃ : (2*(H:ℝ))^d ≤ T^(spreadPower d) := by
      rw [spreadPower,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hs d
    rw [switchPower,pow_add,mul_assoc,mul_pow (2*(H:ℝ))] at h₂
    apply le_of_mul_le_mul_left _ (show 0 < T^(spreadPower d) by positivity)
    exact h₂.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul h₃ hl (by positivity) (by positivity)) hb₀.le).trans_eq (by ring))
  · rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hr hb₀.le).trans h₁

end
end AffineElliott
end
