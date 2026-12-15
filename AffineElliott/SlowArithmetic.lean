module

public import AffineElliott.SlowWave
public import AffineElliott.ArithmeticCubes
public import AffineElliott.FreeBand

/-! # Testing the slow site against the capped arithmetic factors -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {k M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X : ℕ → ℝ} {s : ℕ → GeneralSite} {o : ℕ → Option Candidate} {K B : ℝ}
    {t : ℕ → Fin (k+1) → ℝ} {w : ℕ → ℕ → ℂ}
variable {c : ℕ → Fin k → Candidate} {W : ℕ} {u : ℕ → ℝ}

def remaining {E : Type*} (v : Fin (k+1) → E) := fun j : Fin k => v j.succ

theorem Forms.remaining (ha : Forms a b) (hk : 0 < k) :
    Forms (remaining a) (remaining b) :=
  ⟨hk,fun _ => ha.2.1 _,fun _ _ h => Fin.succ_injective _ (ha.2.2 h)⟩

def SlowTest.modulated (s : GeneralSite) (X : ℝ) (o : Option Candidate) (u : ℝ) (n : ℕ) :=
  s.testOne X o n * arch u n

theorem SlowTest.modulated_disk (h : SlowTest X s o K) (u : ℕ → ℝ) :
    ∀ᶠ i in atTop, ∀ n, 0 < n → ‖modulated (s i) (X i) (o i) (u i) n‖ ≤ 1 := by
  filter_upwards [h.disk] with i hi n hn
  rw [modulated,norm_mul,(arch_phase _).2 n hn,mul_one]
  exact hi n

theorem SlowTest.modulated_rule (h : SlowTest X s o K) (u : ℕ → ℝ) (p : ℕ) (hp : p.Prime) :
    ∀ᶠ i in atTop, PrimeRule (modulated (s i) (X i) (o i) (u i)) p := by
  filter_upwards [h 1,(tendsto_log_atTop.comp h.grows).eventually_ge_atTop 1,
    (slowSplit_grows.comp h.grows).eventually_ge_atTop p] with i hi hl ht
  obtain ⟨ω,hω,he⟩ := (s i).testOne_rule (X i) (o i)
    (slow_split_le hl (zero_lt_one.trans_le hi.1)) hp ht
  refine ⟨ω * arch (u i) p,by rw [norm_mul,(arch_phase _).2 p hp.pos,mul_one];exact hω,?_⟩
  intro n hn hd
  rw [modulated,modulated,he n hn hd,(arch_phase (u i)).1.2.2 _ _ hp.pos hn]
  ring

theorem SlowTest.arithmetic (h : SlowTest X s o K) (ha : Forms a b) (hB : 0 ≤ B)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, Resonance (beta a b) (t i) (X i) B)
    (hq : ∀ᶠ i in atTop, ∀ j, (c i j).q ≤ W)
    (S : ℕ → Fin k → GeneralSite) (d : ℕ) :
    CubeSmall X d (fun i n => AffineElliott.wave (logPhase a b (t i)) n *
      Stretch.readAt (a 0) (b 0) ((s i).testOne (X i) (o i))
        (arithmeticRow (remaining a) (remaining b) W (S i) (c i) (w i)) n) := by
  by_cases hk : k = 0
  · subst k
    simpa [Stretch.readAt,arithmeticRow,siteRow] using h.wave ha hB hM hX hw ht d
  have hf := ha.remaining (Nat.pos_of_ne_zero hk)
  let A := remaining a
  let B' := remaining b
  let T (i) := arithmeticRow A B' W (S i) (c i) (w i)
  refine CubeSmall.approx hX ?_ ?_
  · filter_upwards [h.disk] with i hi n
    rw [Stretch.readAt,norm_mul,wave_norm,one_mul,norm_mul]
    exact disk_weight_mul (hi _) (norm_nonneg _) (arithmeticRow_bound (hw i) _ _ _ _ _ _)
  intro ε hε
  obtain ⟨J,hJ⟩ := (capCost_small A B' hε).exists
  let P := capPeriod M W.factorial J
  let U (i) := if ∀ j, (c i j).q ≤ W then capRow A B' M W J (S i) (c i) (w i)
    else fun _ => 1
  have hu (i) : Weight P (U i) := by
    unfold U
    split
    next hq' => exact capRow_weight _ _ _ (hw i) hq'
    exact Weight.unit _
  refine ⟨_,h.wave ha hB (capPeriod_pos hM W.factorial_pos _) hX hu ht d,?_⟩
  filter_upwards [h.disk,hq,hX.eventually_ge_atTop (formSize A B':ℝ),hX.eventually_ge_atTop 0]
    with i hi hq' hx hx'
  constructor
  · intro n
    rw [Stretch.readAt,norm_mul,wave_norm,one_mul,norm_mul]
    exact disk_weight_mul (hi _) (norm_nonneg _) ((hu i).2 n)
  have he := arithmetic_cap hf hM (hw i) hq' hx (closedDyad_inScale hx') (S i) J
  refine le_trans (b:=∑ n ∈ closedDyad (X i), ‖U i n - T i n‖) (sum_le_sum ?_) ?_
  · intro n _
    rw [norm_sub_rev,← mul_sub,norm_mul,wave_norm,one_mul,Stretch.readAt,Stretch.readAt,
      ← mul_sub,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hi _)
  unfold U
  rw [ite_eq_left hq']
  exact he.trans (mul_le_mul_of_nonneg_right hJ hx')

def tailHeights (u : ℝ) (c : Fin k → Candidate) : Fin (k+1) → ℝ :=
  Fin.cons u (fun j => (c j).t)

theorem SlowTest.kernels (h : SlowTest X s o K) (ha : Forms a b) (hB : 0 ≤ B)
    (hM : 0 < M) (hX : Tendsto X atTop atTop) (hw : ∀ i, Weight M (w i))
    (ht : ∀ᶠ i in atTop, Resonance (beta a b) (tailHeights (u i) (c i)) (X i) B)
    (hq : ∀ᶠ i in atTop, ∀ j, (c i j).q ≤ W)
    (S : ℕ → Fin k → GeneralSite) (d : ℕ) :
    CubeSmall X d (fun i n => modulated (s i) (X i) (o i) (u i) (lin (a 0) (b 0) n) *
      Paired.tailRow a b (fun j => siteKernel (S i j) (c i j) W) (w i) n) := by
  apply (h.arithmetic ha hB hM hX hw ht hq S d).congr hX
  filter_upwards [hX.eventually_ge_atTop (formSize a b:ℝ),hX.eventually_ge_atTop 0]
    with i hi hx n hn
  have he (j) := (mem_Ioc.mp (lin_in_scale ha hi (closedDyad_inScale hx) n hn j)).1
  rw [logWave_integer _ he,Fin.prod_univ_succ]
  have h₁ (j : Fin k) : siteKernel (S i j) (c i j) W (lin (a j.succ) (b j.succ) n) =
      positivePart ((S i j).finitePart (c i j) W) (lin (a j.succ) (b j.succ) n) *
        arch (c i j).t (lin (a j.succ) (b j.succ) n) := by
    rw [siteKernel,positivePart,positivePart,ite_eq_right (he j.succ).ne',
      ite_eq_right (he j.succ).ne',GeneralSite.assemble]
  simp only [Stretch.readAt,arithmeticRow,Paired.tailRow,siteRow,remaining,modulated,h₁,
    prod_mul_distrib,tailHeights,Fin.cons_zero,Fin.cons_succ]
  ring

end
end AffineElliott
end
