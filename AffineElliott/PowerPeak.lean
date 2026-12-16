module

public import AffineElliott.PowerExclude

/-! # From a power obstruction to the exact supremum on a dyad -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Ladder Chowla.MarkedArithmetic Chowla.MarkedGraph
open Chowla.Levels (Word)
variable {D : Scene} {a b B C η : ℝ} {j i d s n : ℕ} {P U H N L : ℝ}
variable {T K : ℝ} {u : ℕ} {f : Word} {M : ℕ → Word → Prop}

def Valid (h : ℕ) (M : ℕ → Word → Prop) :=
  ∀ u f, M u f → Supported u h f ∧ UnitTest f

def average (D : Scene) (M : ℕ → Word → Prop) :=
  (∑ u ∈ starts D.x, peak D M u) / (D.x*D.h)

theorem Valid.or_zero (hv : Valid D.h M) (h : f = 0 ∨ M u f) :
    Supported u D.h f ∧ UnitTest f := by
  rcases h with rfl|h
  · exact ⟨fun _ hn => False.elim (hn rfl),fun _ => by simp⟩
  exact hv u f h

theorem le_peak (hv : Valid D.h M) (h : f = 0 ∨ M u f) : D.sizeAt u f ≤ peak D M u := by
  unfold peak
  refine le_csSup ?_ ⟨f,h,rfl⟩
  let _ : Signal := D.sig
  refine ⟨D.massAt u,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  exact norm_score (f:=fun _ => g) (x:=u) (hv.or_zero hg).2

theorem peak_nonneg (hv : Valid D.h M) (u : ℕ) : 0 ≤ peak D M u :=
  (D.size_nonneg u 0).trans (le_peak hv (Or.inl rfl))

/-- No measurability or attainment assumption on the supremum. -/
theorem peak_bound (w : D.Window a b B C) (hv : Valid D.h M)
    (ht : 4 ≤ T) (hm : D.MassError (1/T^2)) (he : ¬ D.Many (T^3) M) :
    average D M ≤ 1/T := by
  have hx := w.large
  have hx' : 0 < D.x := by linarith
  have hh := w.h_pos
  have hc : (D.X : ℝ) ≤ 2*D.x := by
    unfold Scene.X
    linarith [Nat.ceil_lt_add_one hx'.le]
  have hl : ⌈2*D.x⌉₊ ≤ 2*D.X := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  unfold average starts
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico (le_refl D.X) hl) (fun u _ _ => peak_nonneg hv u))
  have ht' : 0 < T := by linarith
  apply le_trans (b:=(1/T^2)*D.X*D.h) _ (by field_simp; nlinarith)
  apply sum_peak
  intro f hf
  by_contra! hl'
  apply he
  have hm' := many (D:=D) (M:=fun u f => f = 0 ∨ M u f)
    hh (by linarith) hm (fun u hu => ⟨hf u hu,hv.or_zero (hf u hu)⟩) hl'.le
  have hh' : 4*T^2 ≤ T^3 := by rw [show T^3 = T*T^2 by ring];exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  apply hm'.transfer hh'
  intro u g hg hg'
  exact ⟨g,hg'.resolve_left (hg.ne_zero hh),hg.mono hh'⟩

theorem valid_poly (d h : ℕ) (T : ℝ) : Valid h (PolynomialClass d h T) := by
  rintro u f ⟨F,hf⟩
  obtain ⟨l,r,q,hl,_,hr,_,_,ψ,_,hψ,he⟩ := hf.data
  constructor
  · intro n hn
    by_cases h' : n ∈ Ico l r
    · exact ⟨hl.trans (mem_Ico.mp h').1,(mem_Ico.mp h').2.trans_le hr⟩
    exact False.elim (hn (by rw [he,ite_eq_right h']))
  · intro n
    rw [he]
    split
    · rw [norm_mul,Sieve.norm_ePhase,mul_one]
      exact hψ n
    · simp

theorem average_mono {N : ℕ → Word → Prop} (hx : 0 ≤ D.x) (hv : Valid D.h N)
    (hs : ∀ u f, M u f → N u f) : average D M ≤ average D N := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (by positivity)
  refine csSup_le ⟨_,0,Or.inl rfl,rfl⟩ ?_
  rintro _ ⟨g,hg,rfl⟩
  exact le_peak hv (hg.imp_right (hs u g))

variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E β : ℝ}
open ErdosGRH

theorem period_le_power (w : D.Window a b B C) (hη : 0 < η) :
    (D.P:ℝ)^(η/2) ≤ power D.x η := by
  have hp : (0:ℝ) < D.P := by exact_mod_cast (show 0 < D.P by have := w.posP; omega)
  rw [power,rpow_def_of_pos hp,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right w.upperP hη.le]

theorem poly_mean (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hβ : 0 < β) (j s : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ D in scenes a b B C j,
      Sharp D (2*((s+1+2:ℕ):ℝ)) ((D.P:ℝ)^β) →
      average D (PolynomialClass s D.h ((D.P:ℝ)^η)) ≤ 1/(D.P:ℝ)^η := by
  obtain ⟨η,hη,hc,he⟩ := exclude_phase hGRH ha hb hB hC hβ j s
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [he,power_mass ha hb hB hC j hη hc,window,
    ((power_large hη).comp large_x).eventually_ge_atTop 4] with D hn hm hw ht
  intro h
  have hp : (0:ℝ) < D.P := by exact_mod_cast (show 0 < D.P by have := hw.1.posP; omega)
  change 4 ≤ power D.x η at ht
  have hP := period_le_power hw.1 hη
  have h₁ := peak_bound hw.1 (valid_poly (s+1) D.h ((power D.x η)^16)) ht hm (hn h)
  refine (average_mono (zero_le_one.trans hw.1.large.le) (valid_poly (s+1) D.h ((power D.x η)^16)) ?_).trans
    (h₁.trans (one_div_le_one_div_of_le (by positivity) hP))
  rintro u f ⟨F,hf⟩
  exact ⟨F,hf.degree.trans (Nat.le_succ _),
    (hf.mono (hP.trans (le_self_pow₀ (by linarith) (by decide : 16 ≠ 0)))).data⟩

/-- The power estimate for real polynomial phases. All coefficients,
periods, bounded periodic functions and cuts can vary independently. -/
theorem terminal_polynomial (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j s : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      average ⟨σ i,Z i,P,Q,h,S,j⟩ (PolynomialClass s h ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η := by
  obtain ⟨β,hβ,h⟩ := archimedean_power hGRH hs
  obtain ⟨η,hη,he⟩ := poly_mean hGRH (half_pos ha) hb (by linarith : b ≤ 2*B) hC hβ j s
  refine ⟨η,hη,?_⟩
  filter_upwards [h hn ha hb hB hC (by positivity : 0 ≤ 2*((s+1+2:ℕ):ℝ)) j,
    to_window hs.1 hn ha hb hB C,(tendsto_arrays (hn.control hs)).eventually
      (along_iff.mp he)] with i hi hw hp
  intro P Q H S w
  exact hp P Q H S (hw P Q H S w) (hi P Q H S w)

end LastBlock

end
end AffineElliott
end
