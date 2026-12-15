module

public import AffineElliott.Extend

/-! # Recovering complex correlations from the two projected sums -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal signalAt)
variable {d C M : ℕ} {h : Fin d → ℤ} {X : ℕ → ℝ} {l r : ℕ → ℕ}
    {w z : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal}

theorem negligible_times_I {g : ℕ → ℂ} (h : negligible X g) :
    negligible X (fun i => Complex.I * g i) := by
  intro ε he
  filter_upwards [h ε he] with i hi
  rw [norm_mul,Complex.norm_I,one_mul]
  exact hi

theorem read_recombine (z : ℕ → ℕ → ℂ) (s : ℕ → Signal) (i n : ℕ) (hn : 0 < n) :
    projected s z i n + Complex.I * projected s (fun j m => -Complex.I * z j m) i n =
      z i n * (s i).value n := by
  simp only [projected,Chowla.Projection.read,signalAt,ite_eq_right hn.ne',
    mul_assoc Complex.I, neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]
  rw [mul_comm Complex.I,Complex.re_add_im]

theorem Carrier.error (hz : Carrier X s z) (hX : Tendsto X atTop atTop)
    (hw : ∀ k, Weight M (w k)) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k),
      (conj (z k n) - conj (z k (n+1))) * z k n *
        shiftEntry h (s k).value (F k) (w k) n) := by
  intro ε he
  filter_upwards [hX.eventually_ge_atTop 1,hr,hz.slow 1 (C+1) (by positivity) ε he]
    with k hx hk ht
  have h₀ := zero_le_one.trans hx
  have hb : ((C*⌊X k⌋₊:ℕ):ℝ) ≤ (C+1)*X k := by
    rw [Nat.cast_mul]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (Nat.floor_le h₀)
      (by positivity) (by positivity)
  have hsub : Ioc (l k) (r k) ⊆ Ioc 0 (C*⌊X k⌋₊) :=
    fun n hn => mem_Ioc.mpr (hk n hn).1
  refine (norm_sum_le ..).trans (le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => norm_nonneg _)).trans (ht _ hb)))
  apply sum_le_sum
  intro n _
  rw [norm_mul,norm_mul,hz.unit,mul_one,← map_sub,Complex.norm_conj,norm_sub_rev]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (shift_bound h (@Signal.bound (s k)) (hF k) (hw k) n)

/-- Direct vanishing with a distinguished complex signal. Only this
signal needs the uniform twisted-sum hypothesis. The other sites need
boundedness and eventual fixed dilations and may share a shift. -/
theorem ArrayLimit.shifted (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k),
      shiftEntry h (s k).value (F k) (w k) n) := by
  obtain ⟨z,hz⟩ := hs.carrier
  obtain ⟨φ,hφ⟩ := hz.fixed
  let z' := fun i n => -Complex.I * z i n
  have hz' : Carrier X s z' := hz.rotate (by simp)
  have hq (i n) : ‖conj (z i n)‖ ≤ 1 := by rw [Complex.norm_conj,hz.unit]
  have h₁ := hz.sampling_phase hs hGRH hq hφ.conjugate hM hw hF he' hn hh hr
  have h₂ := hz'.sampling_phase hs hGRH hq hφ.conjugate hM hw hF he' hn hh hr
  have h₃ := hz.error hs.large hw hF hr
  intro ε he
  filter_upwards [negligible_add h₃ (negligible_add h₁ (negligible_times_I h₂)) ε he] with k hk
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib] at hk
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) (sum_congr rfl ?_))) hk
  intro n hnk
  have h₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp hnk).1
  have hv : projected s z k n + Complex.I * projected s z' k n =
      z k n * (s k).value n := read_recombine z s k n h₀
  have hu : z k n * conj (z k n) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz.unit]
    simp
  unfold shiftEntry
  linear_combination -(conj (z k (n+1)) * w k n *
    ∏ j, F k j (translateN (h j) n)) * hv -
    (w k n * (s k).value n * ∏ j, F k j (translateN (h j) n)) * hu

end
end AffineElliott
end
