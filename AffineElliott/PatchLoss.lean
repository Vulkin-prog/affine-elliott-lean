module

public import AffineElliott.PeriodicPatch

/-! # Controlling valuation truncation on the image of a patch -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {k M W : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {c : Fin k → Candidate} {X : ℕ → ℝ} {P : Patch} {x : ℝ}

namespace Patch
variable (P : Patch)

def pre (m : ℕ) := (P.h*m+P.r)/P.p
def valid (m : ℕ) := P.p * P.pre m = P.h*m+P.r
def slice (x : ℝ) := (closedDyad x).filter P.valid
def pool (x : ℝ) := (P.slice x).image P.pre

theorem pre_eq {n m : ℕ} (h : P.p*n = P.h*m+P.r) : P.pre m = n := by
  rw [pre,← h,Nat.mul_div_cancel_left _ P.prime.pos]

theorem pre_inj (x : ℝ) : Set.InjOn P.pre (P.slice x) := by
  intro i hi j hj he
  have h : P.h*i+P.r = P.h*j+P.r :=
    ((mem_filter.mp hi).2 : P.p * P.pre i = _).symm.trans
      ((congrArg (P.p * ·) he).trans (mem_filter.mp hj).2)
  exact Nat.eq_of_mul_eq_mul_left P.pos (Nat.add_right_cancel h)

theorem pool_range (ha : Forms a b) (hx : (formSize (P.slope a) (P.shift a b):ℝ) ≤ x)
    (n) (hn : n ∈ P.pool x) (j : Fin k) :
    lin (a j) (b j) n ∈ Ioc 0 ⌊(formSize (P.slope a) (P.shift a b):ℝ)*x⌋₊ := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  obtain ⟨hm',he⟩ := mem_filter.mp hm
  have h := lin_in_scale (P.forms ha) hx (closedDyad_inScale ((Nat.cast_nonneg _).trans hx)) m hm' j
  rw [P.eval a b he j,mem_Ioc] at h
  exact mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left h.1,
    (Nat.le_mul_of_pos_left _ P.prime.pos).trans h.2⟩

theorem loss (ha : Forms a b) (hM : 0 < M) (hw : Weight M w)
    (hq : ∀ j, (c j).q ≤ W) {Y : ℝ} (hx : (formSize (P.slope a) (P.shift a b):ℝ) ≤ Y)
    (s : Fin k → GeneralSite) (J : ℕ) :
    ∑ n ∈ P.pool Y, ‖capRow a b M W J s c w n - arithmeticRow a b W s c w n‖ ≤
      capCost (P.slope a) (P.shift a b) J * Y := by
  let F := fun j => cappedSite (s j) (c j) W J
  let G := fun j => positivePart ((s j).finitePart (c j) W)
  have hf (j) : Weight (capPeriod M W.factorial J) (F j) :=
    ((s j).factorial_stable (hq j)).weight W.factorial_pos J M
  let N := ⌊(formSize (P.slope a) (P.shift a b):ℝ)*Y⌋₊
  calc
    _ ≤ ∑ n ∈ P.pool Y, ∑ j, ‖F j (lin (a j) (b j) n) - G j (lin (a j) (b j) n)‖ := by
      refine sum_le_sum fun n hn => ?_
      have hh := fun j => (mem_Ioc.mp (P.pool_range ha hx n hn j)).1
      rw [arithmeticRow,siteRow,capRow_identity hM W J s c w hq hh,← mul_sub,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
      exact prod_change _ (fun j _ => (hf j).2 _)
        (fun j _ => positivePart_bound ((s j).finite_disk _ _).2.1 _)
    _ ≤ ∑ _j : Fin k, 2*(N:ℝ)/(2:ℝ)^J := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => (lin_sum_le (u:=fun n => ‖F j n - G j n‖)
        (ha.2.1 j) (fun n hn => P.pool_range ha hx n hn j) (fun _ _ => norm_nonneg _)).trans
        (((s j).factorial_stable (hq j)).loss W.factorial_pos J N)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,capCost]
      have hy := (Nat.cast_nonneg _).trans hx
      have hn : (N:ℝ) ≤ (formSize (P.slope a) (P.shift a b):ℝ)*Y := Nat.floor_le (by positivity)
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (2:ℝ)^J))
          (Nat.cast_nonneg k)).trans_eq
      ring

def extend (f : ℕ → ℂ) (m : ℕ) := if P.valid m then f (P.pre m) else 0

theorem mass (x : ℝ) (f : ℕ → ℂ) :
    (∑ m ∈ closedDyad x, ‖P.extend f m‖) = ∑ n ∈ P.pool x, ‖f n‖ := by
  rw [pool,sum_image (P.pre_inj x),slice,sum_filter]
  exact sum_congr rfl fun m _ => by unfold extend; split <;> simp_all

end Patch

theorem quiet_cap {z : ℝ} {J : ℕ → ℕ} (ha : Forms a b) (hX : Tendsto X atTop atTop)
    (hz : 0 ≤ z) (hq : ∀ j, ((c j).q:ℝ) ≤ z) (s : Fin k → GeneralSite)
    (hJ : Tendsto J atTop atTop) :
    Quiet X (fun i n => capRow a b 1 ⌊z⌋₊ (J i) s c (fun _ => 1) n -
      finiteRow a b z s c n) := by
  intro P d
  unfold finiteRow
  rw [arithmetic_floor hz]
  let D := fun i n => capRow a b 1 ⌊z⌋₊ (J i) s c (fun _ => 1) n -
    arithmeticRow a b ⌊z⌋₊ s c (fun _ => 1) n
  have hq' (j) := Nat.le_floor (hq j)
  have hb : ∀ᶠ i in atTop, ∀ n, ‖P.extend (D i) n‖ ≤ 2 := by
    refine Eventually.of_forall fun i n => ?_
    unfold Patch.extend
    split
    · exact (norm_sub_le _ _).trans ((add_le_add
        ((capRow_weight a b (J i) (s:=s) (weight_one 1) hq').2 (P.pre n))
        (arithmeticRow_bound (weight_one 1) a b _ _ _ _)).trans_eq (by norm_num))
    simp
  refine ⟨_,mass_small hX hb ?_,⟨2,by norm_num,hb⟩,?_⟩
  · intro ε hε
    filter_upwards [hX.eventually_ge_atTop (formSize (P.slope a) (P.shift a b)),
      hJ.eventually (capCost_small (P.slope a) (P.shift a b) hε)] with i hx hj
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _),P.mass]
    exact (P.loss ha one_pos (weight_one 1) hq' hx s (J i)).trans
      (mul_le_mul_of_nonneg_right hj ((Nat.cast_nonneg _).trans hx))
  refine Eventually.of_forall fun i n m _ he => ?_
  have hh : P.valid m := by rw [Patch.valid,P.pre_eq he,he]
  rw [Patch.extend,ite_eq_left hh,P.pre_eq he]

end Directions

end
end AffineElliott
end
