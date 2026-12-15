module

public import AffineElliott.Model
public import Chowla.Divisors.Families

/-! # Finite budgets for sampling from a concentrated divisor family -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla.Law

/-- Reciprocal mass of the dilations. -/
def divMass (A : Finset ℕ) := Chowla.Divisors.mass A

/-- The number of allowed divisors of v. -/
def multiplicityAt (A : Finset ℕ) (v : ℕ) := Chowla.Divisors.w A v

/-- Contribution from an integer with atypical divisor multiplicity. -/
def atypical (A : Finset ℕ) (U V : ℝ) (v : ℕ) :=
  if U ≤ multiplicityAt A v ∧ multiplicityAt A v ≤ V then 0 else multiplicityAt A v

theorem multiplicity_nonneg (A : Finset ℕ) (v : ℕ) : 0 ≤ multiplicityAt A v :=
  Chowla.Divisors.w_nonneg _ _

theorem atypical_nonneg (A : Finset ℕ) (U V : ℝ) (v : ℕ) : 0 ≤ atypical A U V v := by
  unfold atypical
  split
  · exact le_rfl
  · exact multiplicity_nonneg _ _

theorem multiplicity_sum (A : Finset ℕ) (v : ℕ) :
    multiplicityAt A v = ∑ d ∈ A, if d ∣ v then (1:ℝ) else 0 :=
  Chowla.Divisors.w_nat _ _

theorem multiplicity_card (A : Finset ℕ) (v : ℕ) :
    multiplicityAt A v = (#(A.filter (fun d => d ∣ v)):ℝ) := by
  rw [multiplicity_sum,← sum_filter]
  simp

theorem raw_to_budget {b : ℕ} {f : ℕ → ℝ} {L : ℝ}
    (hf : Bdd (fun _ n => f n)) (hL : 0 < L)
    (h : ∀ u : Cut, I u b (fun _ n => f n) ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∑ n ∈ Ioc 0 (b*N), f n ≤ 2 * L * N := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  let u : Cut := ⟨U,hU,fun _ _ => 0,by simp,by simp⟩
  have hh := (tendsto_I u b hf).eventually (gt_mem_nhds (show I u b (fun _ n => f n) < 2*L by
    linarith [h u]))
  change ∀ᶠ N in (u.U:Filter ℕ), ∑ n ∈ Ioc 0 (b*N), f n ≤ 2 * L * N
  filter_upwards [hh,(eventually_gt_atTop 0).filter_mono u.large] with N he hN
  have he' : (∑ i ∈ range (b*N), f (i+1)) / (N:ℝ) < 2*L := he
  have hs : (∑ i ∈ range (b*N), f (i+1)) = ∑ n ∈ Ioc 0 (b*N), f n := by
    apply sum_bij' (fun i _ => i+1) (fun n _ => n-1)
    all_goals intros; simp_all only [mem_range,mem_Ioc]
    all_goals omega
  rw [← hs]
  exact ((div_lt_iff₀ (by positivity : (0:ℝ)<N)).mp he').le

/-- The upstream divisor lemma in ordinary finite sums. -/
def DivisorSupply (A : Finset ℕ) (Q : ℕ) (U V η : ℝ) :=
  (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ 0 < divMass A ∧
    ∀ b : ℕ, 0 < b → ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ioc 0 (b*N), multiplicityAt A n) ≤ 2 * (b * divMass A) * N ∧
      (∑ n ∈ Ioc 0 (b*N), atypical A U V n) ≤ 2 * (η * b * divMass A) * N

theorem divMass_count {A : Finset ℕ} {Q : ℕ} (hq : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) : Q * divMass A ≤ (#A:ℝ) := by
  unfold divMass Chowla.Divisors.mass
  rw [mul_sum]
  have he : ∀ d ∈ A, Q * (d:ℝ)⁻¹ ≤ (1:ℝ) := by
    intro d hd
    have h := (ha d hd).1
    rw [← div_eq_mul_inv,div_le_one (by exact_mod_cast hq.trans_le h)]
    exact_mod_cast h
  simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ he

theorem divisor_supply :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < c → ∀ η : ℝ, 0 < η →
      ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
        DivisorSupply A Q (exp ((c-γ)*log (log Q)^2)) (exp ((c+γ)*log (log Q)^2)) η := by
  obtain ⟨c,hc,h⟩ := Chowla.Divisors.families ∅ 1 (by simp) one_pos
  refine ⟨c,hc,fun γ hγ hc' η hη => ?_⟩
  filter_upwards [h γ hγ hc' η hη,eventually_gt_atTop 0] with Q hQ hq
  obtain ⟨A,hA,_,hμ,_,_,hW⟩ := hQ
  have hμ' : 0 < divMass A := hμ
  refine ⟨A,hA,hμ',?_⟩
  intro b hb
  let U := exp ((c-γ)*log (log Q)^2)
  let V := exp ((c+γ)*log (log Q)^2)
  have he (n : ℕ) : atypical A U V n =
      (Chowla.Divisors.w A n / divMass A - Chowla.Divisors.W A U V n) * divMass A := by
    unfold atypical multiplicityAt divMass Chowla.Divisors.W
    split <;> simp [hμ.ne']
  have hw : Bdd (fun _ n => multiplicityAt A n) := Chowla.Divisors.bdd_w A Nat.cast
  have ht : Bdd (fun _ n => atypical A U V n) := by
    refine ⟨A.card,fun _ n => ?_⟩
    rw [abs_of_nonneg (atypical_nonneg _ _ _ _)]
    unfold atypical
    split
    · positivity
    · exact Chowla.Divisors.w_le_card _ _
  have h₁ := raw_to_budget (b:=b) hw (show 0 < (b:ℝ) * divMass A by positivity)
    (fun u => (Chowla.Divisors.I_w u b A (fun d hd => hq.trans_le (hA d hd).1)).le)
  have h₂ := raw_to_budget (b:=b) ht (show 0 < η*b*divMass A by positivity) (fun u => by
    let f := fun n : ℕ => Chowla.Divisors.w A n / divMass A - Chowla.Divisors.W A U V n
    have hf : Bdd (fun _ n => f n) := by
      have ht' := ht.mul (bdd_const (divMass A)⁻¹)
      have hx : ∀ n, atypical A U V n * (divMass A)⁻¹ = f n :=
        fun n => by rw [he,mul_inv_cancel_right₀ hμ'.ne']
      simpa only [hx] using ht'
    have h₃ := mul_le_mul_of_nonneg_right (hW u b) hμ'.le
    simp_rw [he]
    rw [I_mul_const u b hf]
    exact h₃)
  exact h₁.and h₂

end
end AffineElliott
end
