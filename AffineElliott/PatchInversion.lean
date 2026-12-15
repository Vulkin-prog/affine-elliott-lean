module

public import AffineElliott.AffinePatch

/-! # Uniformity and inversion on every fixed affine patch -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {k : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {α K : ℝ} {X : ℕ → ℝ} {s : ℕ → Fin (k+1) → GeneralSite}
    {e : ℕ → Fin (k+1) → Candidate}

def Quiet (X : ℕ → ℝ) (f : ℕ → ℕ → ℂ) :=
  ∀ (P : Patch) (d : ℕ), ∃ V : ℕ → ℕ → ℂ, CubeSmall X d V ∧
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop, ∀ n, ‖V i n‖ ≤ B) ∧
    ∀ᶠ i in atTop, ∀ n m : ℕ, m ∈ closedDyad (X i) → P.p*n = P.h*m+P.r → f i n = V i m

def noFit (v : Fin (k+1) → ℝ) (X : ℕ → ℝ) (s : ℕ → Fin (k+1) → GeneralSite) :=
  ∀ K : ℝ, ∀ᶠ i in atTop, ¬∃ c, SystemFit v (s i) c (X i) K

def raw (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (s : Fin (k+1) → GeneralSite) :=
  markedRow a b s (fun _ => 1)

def model (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (X α : ℝ) (s : Fin (k+1) → GeneralSite)
    (e : Fin (k+1) → Candidate) := freeModel a b X α s e (fun _ => 1)

theorem cuts_top (hα : 0 < α) (hX : Tendsto X atTop atTop) (hs : FreeSites X s α)
    (R : ℝ) : ∀ᶠ i in atTop, ∀ j, R ≤ freeCut (s i) (X i) α j := by
  have hy := (hs.growing hX hα).1 0
  filter_upwards [(slowSplit_grows.comp hy).eventually_ge_atTop R,
    ((split_grows hα).comp hX).eventually_ge_atTop R] with i hi hi' j
  unfold freeCut
  split
  · exact hi
  exact hi'

namespace Patch
variable (P : Patch)

theorem pull_sites (hs : FreeSites X s α) : FreeSites X (fun i => P.pull (s i)) α := hs

theorem raw_eq (hα : 0 < α) (hX : Tendsto X atTop atTop) (hs : FreeSites X s α)
    (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) :
    ∀ᶠ i in atTop, ∀ n m : ℕ, P.p*n = P.h*m+P.r →
      raw a b (s i) n = raw (P.slope a) (P.shift a b) (P.pull (s i)) m := by
  have hy : ∀ᶠ i in atTop, ∀ j, P.p ≤ (s i j).cutoff :=
    eventually_all.mpr fun j => ((hs.growing hX hα).1 j).eventually_ge_atTop _
  filter_upwards [hy] with i hi n m he
  simp only [raw,markedRow,siteRow,one_mul]
  exact prod_congr rfl fun j _ => by
    rw [P.eval a b he, pull, expand_value P.prime (hi j)]

theorem model_eq (hα : 0 < α) (hX : Tendsto X atTop atTop) (hs : FreeSites X s α)
    (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (e : ℕ → Fin (k+1) → Candidate) :
    ∀ᶠ i in atTop, ∀ n m : ℕ, P.p*n = P.h*m+P.r →
      model a b (X i) α (s i) (e i) n =
        model (P.slope a) (P.shift a b) (X i) α (P.pull (s i)) (e i) m := by
  filter_upwards [cuts_top hα hX hs P.p] with i hi n m he
  simp only [model,freeModel,siteRow,one_mul]
  apply prod_congr rfl
  intro j _
  rw [P.eval a b he]
  exact (expand_approx P.prime (hi j) (e i j) (s i j) (X i) _).symm

end Patch

theorem model_bound (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ)
    (hu : α ≤ 1) (hX : Tendsto X atTop atTop) (hs : FreeSites X s α) (e : ℕ → Fin (k+1) → Candidate) :
    ∀ᶠ i in atTop, ∀ n, ‖model a b (X i) α (s i) (e i) n‖ ≤ 1 := by
  filter_upwards [hs 1,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1,hX.eventually_gt_atTop 0]
    with i hi hl hx n
  unfold model
  rw [← common_model hi hu le_rfl hl]
  exact modelRow_bound (weight_one 1) hx zero_lt_one hl (common_admissible hx α (s i) (e i)) _ _ _ _

theorem raw_bound (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ)
    (s : Fin (k+1) → GeneralSite) (n : ℕ) : ‖raw a b s n‖ ≤ 1 := markedRow_bound (weight_one 1) _ _ _

theorem quiet_of_noFit (hG : FreeAssumption k) (ha : Forms a b) (hα : 0 < α)
    (hu : α ≤ 1) (hX : Tendsto X atTop atTop) (hs : FreeSites X s α)
    (hn : noFit (beta a b) X s) : Quiet X (fun i => raw a b (s i)) := by
  intro P d
  refine ⟨_,?_,⟨1,zero_lt_one,Eventually.of_forall (fun _ n => raw_bound _ _ _ n)⟩,
    (P.raw_eq hα hX hs a b).mono fun _ h n m _ => h n m⟩
  apply CubeSmall.of_bound
  intro δ hδ
  obtain ⟨B,hB,hi⟩ := free_inverse hG (P.forms ha) one_pos hα hu d hδ
  filter_upwards [hn (P.backCost (k+1) B),P.pull_sites hs B,hX.eventually_ge_atTop 1]
    with i hi' hi'' hx
  apply le_of_not_gt
  intro he
  obtain ⟨c,hc⟩ := hi _ _ hi'' _ (weight_one 1) he.le
  exact hi' ⟨c,P.push_fit ha hx hB hc⟩

theorem quiet_difference (hG : FreeAssumption k) (ha : Forms a b) (hα : 0 < α)
    (hu : α ≤ 1) (hK : 1 ≤ K) (hX : Tendsto X atTop atTop) (hs : FreeSites X s α)
    (ht : ∀ᶠ i in atTop, SystemFit (beta a b) (s i) (e i) (X i) K) :
    Quiet X (fun i n => raw a b (s i) n - model a b (X i) α (s i) (e i) n) := by
  intro P d
  have hb : 1 ≤ P.cost (k+1) K := le_trans (by linarith) (P.cost_ge ..)
  have hc : ∀ᶠ i in atTop, SystemFit (beta (P.slope a) (P.shift a b))
      (P.pull (s i)) (e i) (X i) (P.cost (k+1) K) := by
    filter_upwards [ht,hX.eventually_ge_atTop 1] with i hi hx
    exact P.pull_fit ha hx hK hi
  refine ⟨_,free_replacement hG (P.forms ha) one_pos hα hu hb hX (P.pull_sites hs)
    (fun _ => weight_one 1) hc d,⟨2,by norm_num,?_⟩,?_⟩
  · filter_upwards [model_bound (P.slope a) (P.shift a b) hu hX (P.pull_sites hs) e] with i hi n
    exact (norm_sub_le _ _).trans ((add_le_add (raw_bound _ _ _ n) (hi n)).trans_eq (by norm_num))
  filter_upwards [P.raw_eq hα hX hs a b,P.model_eq hα hX hs a b e] with i hi hi' n m _ he
  exact congrArg₂ (· - ·) (hi n m he) (hi' n m he)

end Directions

end
end AffineElliott
end
