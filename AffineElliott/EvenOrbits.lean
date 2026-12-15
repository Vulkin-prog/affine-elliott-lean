module

public import AffineElliott.EvenIntervals
public import Chowla.Direct.Main
public import Chowla.Terminal.Initial
public import AffineElliott.PolyCut

/-! # Realizing arbitrary translated correlations at even integer inputs -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal
namespace FH

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {T : Nil G}

open Levels MarkedGraph
variable {D : ℕ → Scene} {r : ℝ}

variable {q κ : ℝ} {a : G.Observable q} {g : G.Orbit}
  {u : Word} {l m : ℕ} {hl : 0 < l} {hu : ∀ n, 0 < n → ‖u n‖ ≤ 1}

/-- Rational variant of Geometry.word_affine from Chowla.Direct.NativeSource
by Vlado Vojdanovski. See NOTICE. Only the evaluations at even inputs
need to match an evaluation of the original orbit at an integer. -/
theorem half_pull (a : G.Observable q) (g : G.Orbit) (l : ℕ) :
    ∃ g' : G.Orbit, ∀ n : ℕ, Geometry.word a g' (↑(2*n:ℕ)) =
      Geometry.word a g ((n:ℤ)-l) := by
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C (-(l:ℚ)) + MvPolynomial.C (1/2:ℚ) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 (1/2:ℚ)) (weightedSupportLE_X _ i)
  let F := G.model.filtration.realification
  refine ⟨F.polynomialOrbitSubstitute f hf g, fun n => ?_⟩
  exact congrArg (fun y : F.Group => a.val.observable (QuotientGroup.mk y))
    (F.polynomialOrbitSubstitute_eval f hf g (fun _ => ↑(2*n:ℕ))
      (fun _ => (n:ℤ)-l) (fun _ => by simp [f];ring))

def fullTest (a : G.Observable q) (g : G.Orbit) (h n : ℕ) :=
  if n ∈ Ico 1 (1+h) then conj (Geometry.word a g n) else 0

theorem full_supported (a : G.Observable q) (g : G.Orbit) (h : ℕ) :
    MarkedGraph.Supported 1 h (fullTest a g h) := by
  intro n hn
  by_contra he
  exact hn (by simp [fullTest,he])

theorem full_bound (a : G.Observable q) (g : G.Orbit) (h : ℕ) :
    UnitTest (fullTest a g h) := by
  intro n
  unfold fullTest
  split
  · rw [RCLike.norm_conj]
    exact Geometry.word_bound ..
  simp

theorem full_native (a : G.Observable q) (g : G.Orbit) (h : ℕ) (hr : 0 ≤ r) (hq : q ≤ r) :
    NativeTest G h r 1 (fullTest a g h) := by
  refine ⟨Terminal.conjugate (Geometry.retest a g),a.property.1.mono hq,a.property.2,
    1,1+h,1,le_rfl,by omega,le_rfl,one_pos,by simpa using one_le_exp_iff.mpr hr,
    fun _ => 1,fun _ => rfl,fun _ => by simp,fun n => ?_⟩
  simp only [fullTest,one_mul]
  rfl

theorem pull_score {g' : G.Orbit} (he : ∀ n : ℕ, Geometry.word a g' (↑(2*n:ℕ)) =
      Geometry.word a g ((n:ℤ)-l)) :
    (window u l m hl hu).sizeAt 1 (fullTest a g' (2*(l+m))) =
    ‖∑ x ∈ Ico (0:ℤ) m, u (l+x.toNat) * star (Geometry.word a g x)‖ := by
  rw [window_score]
  congr 1
  symm
  refine sum_bij' (fun x _ => l+x.toNat) (fun n _ => (n:ℤ)-l) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Ico] at hx ⊢
    omega
  · intro n hn
    rw [mem_Ico] at hn ⊢
    omega
  · intro x hx
    rw [mem_Ico] at hx
    omega
  · intro n hn
    rw [mem_Ico] at hn
    omega
  intro x hx
  rw [mem_Ico] at hx
  have hi : 2*(l+x.toNat) ∈ Ico 1 (1+2*(l+m)) := mem_Ico.mpr (by omega)
  rw [fullTest,ite_eq_left hi,he,show (↑(l+x.toNat):ℤ)-l = x by omega]
  rfl

theorem many_of_inverse (hm : 0 < m) (hr : 0 ≤ r) (hq : q ≤ r)
    (hκ : ((2*(l+m):ℕ):ℝ) ≤ exp r * (κ*m)) (hc : κ ≤
      ‖finiteCorrelation (Ico (0:ℤ) m) (fun x => u (l+x.toNat)) (Geometry.word a g)‖) :
    ∃ f, NativeTest G (2*(l+m)) r 1 f ∧ (window u l m hl hu).Large (exp r) 1 f := by
  obtain ⟨g',he⟩ := half_pull a g l
  refine ⟨fullTest a g' (2*(l+m)),full_native a g' _ hr hq,
    full_supported a g' _,full_bound a g' _,window_mass,?_⟩
  rw [pull_score he]
  rw [finiteCorrelation,expect_eq_sum_div_card,Int.card_Ico,sub_zero,Int.toNat_natCast,
    norm_div,Complex.norm_natCast,le_div_iff₀ (by positivity)] at hc
  exact hκ.trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)


attribute [local instance] Roster.fin

theorem Quiet.upper {u : ℕ → Word} {l m : ℕ → ℕ} {C : ℝ}
    (hc : Quiet u l m) (hl : ∀ i, 0 < l i) (hu : AlongPrimes u)
    (hm : Tendsto m atTop atTop) (hC : ∀ᶠ i in atTop, ((l i:ℝ)+m i) ≤ C*m i)
    (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, blockGowers (s+1) (u i) (l i) (m i) ≤ δ := by
  obtain ⟨A,κ,hκ,hi,_,q,_,B,S,rfl⟩ := Direct.exists_source s hs δ hδ
  let r := max (max 1 q) (2*C/κ)
  have hr : 1 ≤ r := (le_max_left ..).trans (le_max_left ..)
  have hq : q ≤ r := (le_max_right ..).trans (le_max_left ..)
  have ht : 2*C ≤ exp r * κ :=
    (div_le_iff₀ hκ).mp ((le_max_right .. : 2*C/κ ≤ r).trans (by linarith [add_one_le_exp r]))
  have h := window_data hl hu hm hc
  have hB : ∀ᶠ i in atTop, ∀ j : B.I,
      ¬(windows m hl hu i).Many (exp r) (NativeTest (B.space j) (2*(l i+m i)) r) :=
    eventually_all.mpr fun j => h.excluded _ hs (B.space j) r hr
  filter_upwards [hB,hC,hm.eventually (eventually_gt_atTop 0)] with i hb hci hmi
  by_contra! he
  obtain ⟨w,hw,hcorr⟩ := hi _ hmi (fun x => u i (l i+x.toNat))
    (fun x _ => hu.1 i _ (Nat.add_pos_left (hl i) _)) he
  rcases (B.source_mem_iff S w).mp hw with rfl | ⟨j,a,_,g,rfl⟩
  · simp [finiteCorrelation] at hcorr
    exact hκ.not_ge hcorr
  have h' : ((2*(l i+m i):ℕ):ℝ) ≤ exp r*(κ*m i) := by
    push_cast
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (m i))]
  obtain ⟨f,hf,hf'⟩ := many_of_inverse (hl:=hl i) (hu:=hu.1 i)
    hmi (zero_le_one.trans hr) hq h' hcorr
  exact hb j (h.many (i:=i) (zero_le_one.trans hr) hf hf')

/-- An interval version with the loss from changing the cyclic normalization. -/
theorem block_raise (d : ℕ) (u : Word) (l : ℕ) (hm : 0 < m) :
    blockDensity d * blockGowers (d+1) u l m ^ (2^(d+1)) ≤
      blockGowers (d+2) u l m ^ (2^(d+1)) := by
  let : NeZero m := ⟨hm.ne'⟩
  have he := blockGowers_cyclic d u l m
  rw [← gowersNorm_pow] at he
  exact he.trans (pow_le_pow_left₀ (gowersNorm_nonneg _ _)
    ((gowersNorm_le_succ _ _).trans (cyclicBlock_upper (d+1) u l m)) _)

end FH

end
end AffineElliott
end
