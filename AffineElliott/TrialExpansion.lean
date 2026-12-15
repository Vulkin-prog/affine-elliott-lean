module

public import AffineElliott.MomentSlices
public import AffineElliott.Likelihood

/-! # Distinct shifts suffice to evaluate the reference product -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Coefficient in the expansion of a product of real parts. -/
def splitCoefficient (K : ℕ → ℂ) (J C : Finset ℕ) :=
  (∏ i ∈ C, conj (K i)/2) * (∏ i ∈ J \ C, K i/2)

theorem split_norm {K : ℕ → ℂ} {J C : Finset ℕ} (hc : C ⊆ J)
    (hk : ∀ i ∈ J, ‖K i‖ ≤ 1) : ‖splitCoefficient K J C‖ ≤ 1 := by
  rw [splitCoefficient,norm_mul,norm_prod,norm_prod]
  have h₁ : (∏ i ∈ C, ‖conj (K i)/2‖) ≤ 1 := by
    apply prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i hi
    rw [norm_div,RCLike.norm_conj,Complex.norm_ofNat]
    linarith [hk i (hc hi)]
  refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) h₁).trans ?_
  apply prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i hi
  rw [norm_div,Complex.norm_ofNat]
  linarith [hk i (mem_sdiff.mp hi).1]

theorem split_congr {K L : ℕ → ℂ} {J C : Finset ℕ} (hc : C ⊆ J)
    (he : ∀ i ∈ J, K i = L i) : splitCoefficient K J C = splitCoefficient L J C := by
  unfold splitCoefficient
  congr 1
  · exact prod_congr rfl fun i hi => by rw [he i (hc hi)]
  · exact prod_congr rfl fun i hi => by rw [he i (mem_sdiff.mp hi).1]

theorem split_product (r K : ℕ → ℂ) (J : Finset ℕ) (x : ℕ) :
    ((∏ i ∈ J, (r (x+i) * K i).re : ℝ):ℂ) =
      ∑ C ∈ J.powerset, mixedTerm r J C x * splitCoefficient K J C := by
  have he (z k : ℂ) : ((z*k).re:ℂ) = conj z * (conj k/2) + z*(k/2) := by
    rw [Complex.re_eq_add_conj,map_mul]
    ring
  simp_rw [Complex.ofReal_prod,he]
  rw [prod_add]
  apply sum_congr rfl
  intro C hC
  have hsub := mem_powerset.mp hC
  have hh : mixedTerm r J C x = (∏ i ∈ C, conj (r (x+i))) * ∏ i ∈ J \ C, r (x+i) := by
    unfold mixedTerm
    rw [← prod_sdiff hsub, mul_comm]
    congr 1
    · exact prod_congr rfl fun i hi => ite_eq_left hi
    · exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [hh,splitCoefficient,prod_mul_distrib,prod_mul_distrib]
  ring

variable {X : ℕ → ℝ} {r : ℕ → ℕ → ℂ} {P H : ℕ} {J : Finset ℕ}

theorem mixed_real_product (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hJ : J.Nonempty) (hP : 0 < P)
    (T M : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ M)
    (K : ℕ → ℕ → ℕ → ℂ) (hk : ∀ l x, ∀ i ∈ J, ‖K l x i‖ ≤ 1)
    (hfree : ∀ l x y, sameSlice P (D l) x y → ∀ i ∈ J, K l x i = K l y i) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
      ∏ i ∈ J, (r l (x+i) * K l x i).re) := by
  let f := fun C l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
    mixedTerm (r l) J C x * splitCoefficient (K l x) J C
  have hn : negligible X (fun l => ∑ C ∈ J.powerset, f C l) := by
    refine negligible_sum hX _ _ (fun C hC => ?_)
    exact moment_slices hX hr hm hJ C hP T M D hD
      (fun l x => splitCoefficient (K l x) J C)
      (fun l x => split_norm (mem_powerset.mp hC) (hk l x))
      (fun l x y h => split_congr (mem_powerset.mp hC) (hfree l x y h))
  intro ε hε
  filter_upwards [hn ε hε] with l hl
  rw [← Complex.norm_real,Complex.ofReal_sum]
  simp_rw [split_product]
  rwa [sum_comm]

theorem trial_excess (H : ℕ) (S K : ℕ → ℂ) :
    trial H S K - 1 =
      ∑ J ∈ (range H).powerset.erase ∅, ∏ i ∈ J, (S i * K i).re := by
  rw [trial, prod_one_add,sum_erase_eq_sub (by simp),prod_empty]

/-- In the original law, each factor reads a distinct nonnegative shift.
No claim of independence of the complex letters is needed. -/
theorem trial_average (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hP : 0 < P)
    (T M : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ M)
    (K : ℕ → ℕ → ℕ → ℂ) (hk : ∀ l x, ∀ i ∈ range H, ‖K l x i‖ ≤ 1)
    (hfree : ∀ l x y, sameSlice P (D l) x y → ∀ i ∈ range H, K l x i = K l y i) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
      (trial H (fun i => r l (x+i)) (K l x) - 1)) := by
  simp_rw [trial_excess,sum_comm (s:=Ioc 0 _)]
  refine negligible_sum hX _ (fun J l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
    ∏ i ∈ J, (r l (x+i) * K l x i).re) (fun J hJ => ?_)
  have hsub := mem_powerset.mp (mem_erase.mp hJ).2
  exact mixed_real_product hX hr hm (ne_empty_iff_nonempty.mp (mem_erase.mp hJ).1) hP T M D hD K
    (fun l x i hi => hk l x i (hsub hi))
    (fun l x y he i hi => hfree l x y he i (hsub hi))

end
end AffineElliott
end
