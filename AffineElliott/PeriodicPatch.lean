module

public import AffineElliott.RealCap
public import AffineElliott.PatchInversion
public import AffineElliott.ProfileSelection

/-! # One sequence of periodic approximants working on two lattice scales -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {X Y : ℕ → ℝ} {P : Patch} {f : ℕ → ℕ → ℂ}

/-- V reads the original sequence at the new patch index. The functions A
have fixed period for each truncation, uniformly in the array index. -/
structure Ladder (X Y : ℕ → ℝ) (P : Patch) (f : ℕ → ℕ → ℂ) where
  V : ℕ → ℕ → ℂ
  A : ℕ → ℕ → ℕ → ℂ
  limit : ℕ → ℝ
  period : ℕ → ℕ
  grows : Tendsto limit atTop atTop
  pos : ∀ r, 0 < period r
  bounded : ∀ᶠ i in atTop, ∀ m, ‖V i m‖ ≤ 1
  exact_read : ∀ᶠ i in atTop, ∀ n m, P.p*n = P.h*m+P.r → f i n = V i m
  periodic : ∀ᶠ r in atTop, ∀ᶠ i in atTop, Weight (period r) (A r i)
  small : ∀ W : ℕ → ℕ, Tendsto W atTop atTop → (∀ᶠ i in atTop, (W i:ℝ) ≤ limit i) →
    ∀ d, CubeSmall X d (fun i m => V i m - A (W i) i m) ∧
         CubeSmall Y d (fun i m => V i m - A (W i) i m)

def Approx (X Y : ℕ → ℝ) (f : ℕ → ℕ → ℂ) :=
  (∀ᶠ i in atTop, ∀ n, ‖f i n‖ ≤ 1) ∧ ∀ P : Patch, Nonempty (Ladder X Y P f)

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {z : ℕ → ℝ}
    {s : ℕ → Fin k → GeneralSite} {c : ℕ → Fin k → Candidate}
    {w : ℕ → ℕ → ℂ} {W J : ℕ → ℕ} {d : ℕ} {B : ℝ}

def finiteRow (a : Fin k → ℕ) (b : Fin k → ℤ) (z : ℝ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) :=
  arithmeticRow a b z s c (fun _ => 1)

def Patch.stages (P : Patch) (s : Fin k → GeneralSite) (c : Fin k → Candidate) (z : ℝ) :=
  P.pull (auxSites s c z 0)

theorem peel_finite {z : ℝ} (hz : P.p ≤ z) (s : GeneralSite) (c : Candidate) (n : ℕ) :
    positivePart (s.finitePart c z) n =
      positivePart ((expand P.prime (s.flatSite c z 0)).finitePart c.flat z) (P.p*n) := by
  have h := congrFun (flat_kernel s c z 0 z) n
  rw [min_self] at h
  rw [← h,siteKernel]
  by_cases hn : n = 0
  · simp [hn,positivePart]
  have hp := mul_pos P.prime.pos (Nat.pos_of_ne_zero hn)
  rw [positivePart,positivePart,ite_eq_right hn,ite_eq_right hp.ne',
    ← expand_model P.prime hz c.flat _ (Nat.pos_of_ne_zero hn),GeneralSite.assemble]
  simp [Candidate.flat,arch]

theorem Patch.finite_eq (P : Patch) {z : ℝ} (hz : P.p ≤ z)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (s : Fin k → GeneralSite) (c : Fin k → Candidate)
    (n m : ℕ) (he : P.p*n = P.h*m+P.r) :
    finiteRow a b z s c n = finiteRow (P.slope a) (P.shift a b) z
      (P.stages s c z) (flats c) m := by
  unfold finiteRow arithmeticRow siteRow
  refine congrArg (1 * ·) (prod_congr rfl fun j _ => ?_)
  rw [P.eval a b he j]
  exact peel_finite hz _ _ _

theorem finite_approx (ha : Forms a b) (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (hz : Tendsto z atTop atTop)
    (ht : ∀ᶠ i in atTop, z i ≤ splitScale (X i) 1 ∧ z i ≤ splitScale (Y i) 1)
    (hc : ∀ᶠ i in atTop, ∀ j, ((c i j).q:ℝ) ≤ B)
    (s : ℕ → Fin k → GeneralSite) :
    Approx X Y (fun i => finiteRow a b (z i) (s i) (c i)) := by
  refine ⟨Eventually.of_forall (fun _ _ => arithmeticRow_bound (weight_one 1) ..),?_⟩
  intro P
  let S := fun i => P.stages (s i) (c i) (z i)
  let E := fun i => flats (c i)
  let A := fun r i m => bandProduct (S i) (E i) r (z i) *
    capRow (P.slope a) (P.shift a b) 1 r r (S i) (E i) (fun _ => 1) m
  have hq : ∀ᶠ r : ℕ in atTop, ∀ᶠ i in atTop, ∀ j, (E i j).q ≤ r :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop B).mono fun r hr =>
      hc.mono fun _ hi j => Nat.cast_le.mp ((hi j).trans hr)
  refine ⟨⟨(fun i => finiteRow (P.slope a) (P.shift a b) (z i) (S i) (E i)),A,z,
    (fun r => capPeriod 1 r.factorial r),hz,(fun r => capPeriod_pos one_pos r.factorial_pos r),
    Eventually.of_forall (fun _ _ => arithmeticRow_bound (weight_one 1) ..),
    (hz.eventually_ge_atTop P.p).mono (fun i hi => P.finite_eq hi a b (s i) (c i)),?_,?_⟩⟩
  · filter_upwards [hq] with r hr
    filter_upwards [hr] with i hi
    exact (capRow_weight _ _ r (s:=S i) (weight_one 1) hi).scale (bandProduct_bound ..)
  intro W hW hw d
  have hwe : ∀ᶠ i in atTop, (W i:ℝ) ≤ z i ∧ ∀ j, (E i j).q ≤ W i := by
    filter_upwards [hw,hc,(tendsto_natCast_atTop_atTop.comp hW).eventually_ge_atTop B] with i hi hi' h
    exact ⟨hi,fun j => Nat.cast_le.mp ((hi' j).trans h)⟩
  have hh := fun {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
      (hl : ∀ᶠ i in atTop, z i ≤ splitScale (T i) 1) =>
    real_arithmetic_cap (P.forms ha) one_pos (fun _ => weight_one 1) hT hW hW hwe
      (s:=S) (B:=B) (hl.and hc) d
  exact ⟨hh hX (ht.mono fun _ hi => hi.1),hh hY (ht.mono fun _ hi => hi.2)⟩

end Directions

end
end AffineElliott
end
