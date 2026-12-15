module

public import AffineElliott.PolyCut
public import AffineElliott.DualCube

/-! # Embedding a shorter block in the original cyclic group -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
open scoped BigOperators

def cyclicCut (N : ℕ) (f : ℕ → ℂ) (a m : ℕ) (x : ZMod N) :=
  if x.val < m then f (a+x.val) else 0

theorem cyclicCut_upper {N : ℕ} [NeZero N] (d : ℕ) (f : ℕ → ℂ) (a m : ℕ) (hm : 0 < m) (hN : 2*m < N) :
    gowersNorm (d+1) (cyclicCut N f a m) ≤ blockGowers (d+1) f a m := by
  let Q := Ico (0:ℤ) (0+m)
  have hQ : Q.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have he := integerInterval_reflectsPairSums N 0 (0+m) (by omega)
  let g := fun z : ℤ => f (a+z.toNat)
  have h : imageExtension (integerCyclicMap N) Q g = cyclicCut N f a m := by
    funext x
    by_cases hx : x.val < m
    · have hz : (x.val:ℤ) ∈ Q := mem_Ico.mpr ⟨by omega,by omega⟩
      have hh := imageExtension_apply he.injOn g hz
      have he' : integerCyclicMap N (x.val:ℤ) = x := by
        change ((x.val:ℤ) : ZMod N) = x
        rw [Int.cast_natCast,ZMod.natCast_zmod_val]
      rw [he'] at hh
      simpa only [Q,g,cyclicCut,ite_eq_left hx,Int.toNat_natCast] using hh
    rw [cyclicCut,ite_eq_right hx,imageExtension_eq_zero]
    rintro ⟨z,hz,rfl⟩
    rw [Finset.mem_coe,mem_Ico] at hz
    have hh : integerCyclicMap N z = (z.toNat : ZMod N) := by
      change (z : ZMod N) = _
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hz.1]
    rw [hh,ZMod.val_natCast_of_lt (by omega)] at hx
    omega
  rw [← h]
  simpa only [Q,zero_add,g,blockGowers] using
    gowersNorm_imageExtension_le_finiteSupport d _ Q hQ he g

theorem cyclicCut_test {N : ℕ} [NeZero N] (f : ℕ → ℂ) (a m : ℕ) (hm : m ≤ N)
    (h : ZMod N → ℂ) :
    (∑ x : ZMod N, cyclicCut N f a m x * h x) =
      ∑ n ∈ Ico a (a+m), f n * h ((n:ZMod N)-a) := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  symm
  refine sum_of_injOn (fun n : ℕ => (n : ZMod N)) ?_ (fun _ _ => mem_univ _) ?_ ?_
  · intro i hi j hj he
    have h₁ := (mem_range.mp hi).trans_le hm
    have h₂ := (mem_range.mp hj).trans_le hm
    simpa only [ZMod.val_natCast_of_lt h₁,ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val he
  · intro x _ hx
    have he : ¬ x.val < m := fun h => hx ⟨x.val,mem_range.mpr h,ZMod.natCast_zmod_val x⟩
    rw [cyclicCut,ite_eq_right he,zero_mul]
  · intro n hn
    have h' := mem_range.mp hn
    rw [cyclicCut,ZMod.val_natCast_of_lt (h'.trans_le hm),ite_eq_left h',Nat.cast_add,
      add_sub_cancel_left]

def originalTest (s a m : ℕ) [NeZero m] (F G : ℕ → ℂ) (n : ℕ) :=
  G n * dualCube s (cyclicBlock F a m) ((n:ZMod (3*m))-a)

theorem originalTest_lower (d : ℕ) (a m : ℕ) [NeZero m] (D G : ℕ → ℂ) :
    (3*m:ℝ) * (blockDensity d * blockGowers (d+1) (fun n => D n * G n) a m ^ (2^(d+1))) ≤
      ‖∑ n ∈ Ico a (a+m), D n * originalTest (d+1) a m (fun n => D n * G n) G n‖ := by
  let F := fun n => D n * G n
  have h : blockDensity d * blockGowers (d+1) F a m ^ (2^(d+1)) ≤
      ‖gowersMoment (d+1) (cyclicBlock F a m)‖ :=
    (blockGowers_cyclic d F a m).trans (Complex.re_le_norm _)
  rw [dualCube_identity,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,ZMod.card] at h
  have hm := NeZero.pos m
  rw [le_div_iff₀' (by positivity)] at h
  have he := cyclicCut_test F a m (show m ≤ 3*m by omega) (dualCube (d+1) (cyclicBlock F a m))
  change (∑ x : ZMod (3*m), cyclicBlock F a m x * _) = _ at he
  rw [he,Nat.cast_mul,Nat.cast_ofNat] at h
  simpa only [F,originalTest,mul_assoc] using h

theorem pair_cube_sum {N : ℕ} [NeZero N] (d p q a m : ℕ) (hm : 0 < m) (hN : 2*m < N)
    (u v : ZMod N) (G : ℕ → ℂ) {F : ZMod N → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖∑ n ∈ Ico a (a+m), G n * (dualCube (d+1) F (p • ((n:ZMod N)-a) + u) *
      star (dualCube (d+1) F (q • ((n:ZMod N)-a) + v)))‖ ≤
      N * blockGowers (pairOrder (d+1)) G a m := by
  have hn := NeZero.pos N
  have h := dualCube_pair d p q u v (cyclicCut N G a m) hF
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,ZMod.card,
    div_le_iff₀' (by positivity)] at h
  have he := cyclicCut_test G a m (show m ≤ N by omega)
    (fun x => dualCube (d+1) F (p • x + u) * star (dualCube (d+1) F (q • x + v)))
  rw [he] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Nat.sub_add_cancel (pairOrder_pos d)]
  exact cyclicCut_upper _ _ _ _ hm hN

end
end AffineElliott
end
