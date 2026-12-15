module

public import AffineElliott.PolyPhase
public import AffineElliott.GlobalGowers

/-! # Transferring a polynomial correlation from any subinterval to the dyad -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
open scoped BigOperators

theorem cyclicBlock_upper (d : ℕ) (f : ℕ → ℂ) (a m : ℕ) [NeZero m] :
    gowersNorm (d+1) (cyclicBlock f a m) ≤ blockGowers (d+1) f a m := by
  have hm := NeZero.pos m
  let Q := Ico (0:ℤ) (0+m)
  have hQ : Q.Nonempty := ⟨0,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have he := integerInterval_reflectsPairSums (3*m) 0 (0+m) (by omega)
  let g := fun z : ℤ => f (a+z.toNat)
  have h : imageExtension (integerCyclicMap (3*m)) Q g = cyclicBlock f a m := by
    funext x
    by_cases hx : x.val < m
    · have hz : (x.val:ℤ) ∈ Q := mem_Ico.mpr ⟨by omega,by omega⟩
      have hh := imageExtension_apply he.injOn g hz
      have he' : integerCyclicMap (3*m) (x.val:ℤ) = x := by
        change ((x.val:ℤ) : ZMod (3*m)) = x
        rw [Int.cast_natCast,ZMod.natCast_zmod_val]
      rw [he'] at hh
      simpa only [Q,g,cyclicBlock,ite_eq_left hx,Int.toNat_natCast] using hh
    rw [cyclicBlock,ite_eq_right hx,imageExtension_eq_zero]
    rintro ⟨z,hz,rfl⟩
    rw [Finset.mem_coe,mem_Ico] at hz
    have hh : integerCyclicMap (3*m) z = (z.toNat : ZMod (3*m)) := by
      change (z : ZMod (3*m)) = _
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hz.1]
    rw [hh,ZMod.val_natCast_of_lt (by omega)] at hx
    omega
  rw [← h]
  simpa only [Q,zero_add,g,blockGowers] using
    gowersNorm_imageExtension_le_finiteSupport d _ Q hQ he g

theorem cyclicBlock_disk {m : ℕ} [NeZero m] {f : ℕ → ℂ} (a : ℕ)
    (hf : ∀ n ∈ Ico a (a+m), ‖f n‖ ≤ 1) (x : ZMod (3*m)) :
    ‖cyclicBlock f a m x‖ ≤ 1 := by
  rw [cyclicBlock]
  split
  · exact hf _ (mem_Ico.mpr (by omega))
  · simp

theorem cyclicBlock_partial {a i r m : ℕ} [NeZero m] (hir : i+r ≤ m)
    (f : ℕ → ℂ) :
    (∑ x : ZMod (3*m), cyclicBlock f a m x * finiteIndicator (cyclicInterval i r) x) =
      ∑ n ∈ Ico (a+i) (a+i+r), f n := by
  let J := cyclicInterval (i:ZMod (3*m)) r
  rw [← Finset.sum_subset (subset_univ J) (fun x _ hx => by
    rw [finiteIndicator,ite_eq_right hx,mul_zero])]
  rw [show (∑ x ∈ J, cyclicBlock f a m x * finiteIndicator J x) =
      ∑ x ∈ J, cyclicBlock f a m x from sum_congr rfl fun x hx => by
        rw [finiteIndicator,ite_eq_left hx,mul_one]]
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  unfold J cyclicInterval
  have h : ∀ n ∈ range r, ((i:ZMod (3*m)) + n).val = i+n := by
    intro n hn
    rw [← Nat.cast_add,ZMod.val_natCast_of_lt (by have := mem_range.mp hn; omega)]
  rw [sum_image]
  · exact sum_congr rfl fun n hn => by
      rw [cyclicBlock,h n hn,ite_eq_left (by have := mem_range.mp hn; omega),add_assoc]
  intro n hn l hl e
  have he := congrArg ZMod.val e
  rw [h n hn,h l hl] at he
  omega

theorem cyclicBlock_sum (a m : ℕ) [NeZero m] (f : ℕ → ℂ) :
    (∑ x : ZMod (3*m), cyclicBlock f a m x) = ∑ n ∈ Ico a (a+m), f n := by
  have hh := cyclicBlock_partial (a:=a) (i:=0) (r:=m) (m:=m) (by simp) f
  rw [add_zero] at hh
  refine Eq.trans (sum_congr rfl fun x _ => ?_) hh
  by_cases hx : x.val < m
  · have hi : x ∈ cyclicInterval ((0:ℕ) : ZMod (3*m)) m := by
      exact mem_image.mpr ⟨x.val,mem_range.mpr hx,by simp⟩
    rw [finiteIndicator,ite_eq_left hi,mul_one]
  · rw [cyclicBlock,ite_eq_right hx,zero_mul]

theorem polyTwist_block {f : ℕ → ℂ} {d m : ℕ} (a : ℕ) (hm : 0 < m)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ d) :
    ‖∑ n ∈ Ico a (a+m), polyTwist f p n‖ ≤
      3*(m:ℝ) * blockGowers (d+1) f a m := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := (norm_expect_le_gowersNorm d (cyclicBlock (polyTwist f p) a m)).trans
    (cyclicBlock_upper d _ _ _)
  rw [Fintype.expect_eq_sum_div_card,cyclicBlock_sum,ZMod.card,norm_div,Complex.norm_natCast,
    Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ (by positivity),mul_comm (blockGowers _ _ _ _),
    blockGowers_poly hp] at h
  exact h

def cutLevel (d : ℕ) (δ : ℝ) := (δ/6/2) ^ (2^(d+2)+1) / 4

theorem cutLevel_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 < cutLevel d δ := by
  unfold cutLevel
  positivity

theorem global_from_twist {Y δ : ℝ} {I : Finset ℕ} {f : ℕ → ℂ} {d : ℕ} {p : Polynomial ℝ}
    (hy : 4 ≤ Y) (hi : InScale Y I) (hδ : 0 < δ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hp : p.natDegree ≤ d+1) (he : δ*Y ≤ ‖∑ n ∈ I, polyTwist f p n‖) :
    cutLevel d δ ≤ globalGowers (d+2) f Y := by
  have hy₀ : 0 < Y := by linarith
  have hi' : I.Nonempty := by
    by_contra! h
    rw [h,sum_empty,norm_zero] at he
    exact (not_le.mpr (mul_pos hδ hy₀)) he
  let m := dyadSize Y
  let a := ⌈Y⌉₊
  have hm : 0 < m := dyadSize_pos hy
  have : NeZero m := ⟨hm.ne'⟩
  have hu : (m:ℝ) ≤ 2*Y := closedDyad_card (by linarith)
  have hs : I ⊆ Ico a (a+m) := by
    change I ⊆ Ico ⌈Y⌉₊ (⌈Y⌉₊ + dyadSize Y)
    rw [← closedDyad_eq hy]
    intro n hn
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (hi.2 n hn).1,Nat.le_floor (hi.2 n hn).2⟩
  obtain ⟨b,c,hbc,rfl⟩ := hi.endpoints hi'
  let i := b-a
  let r := c-b
  have hb := (mem_Ico.mp (hs (mem_Ico.mpr (show b ≤ b ∧ b < c from ⟨le_rfl,hbc⟩)))).1
  have hc := (mem_Ico.mp (hs (mem_Ico.mpr (show b ≤ c-1 ∧ c-1 < c by omega)))).2
  have hir : i+r ≤ m := by unfold i r; omega
  let g := cyclicBlock (polyTwist f p) a m
  have hg := cyclicBlock_disk (m:=m) (f:=polyTwist f p) a (fun n _ => polyTwist_bound hf p n)
  let F := fun x => g x * finiteIndicator (cyclicInterval i r) x
  have h₁ : δ/6 ≤ ‖𝔼 x, F x‖ := by
    rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,ZMod.card,Nat.cast_mul,
      Nat.cast_ofNat,le_div_iff₀ (by positivity)]
    unfold F g
    rw [cyclicBlock_partial hir,show a+i=b by unfold i; omega,show b+r=c by unfold r; omega]
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hu hδ.le]) he
  have h₂ : δ/6 ≤ 1 := by
    refine h₁.trans ((RCLike.norm_expect_le (K:=ℂ)).trans (Finset.expect_le univ_nonempty fun x _ => ?_))
    unfold F
    rw [finiteIndicator]
    split <;> simp [g,hg]
  have h₃ := gowersNorm_transfer_cyclicInterval d g hg i r (by positivity) h₂
    (h₁.trans (norm_expect_le_gowersNorm (d+1) F))
  have h₄ := h₃.trans (cyclicBlock_upper (d+1) _ _ _)
  rw [blockGowers_poly hp] at h₄
  exact h₄

theorem blockGowers_scale (c : ℂ) (d : ℕ) (f : ℕ → ℂ) (a m : ℕ) :
    blockGowers (d+1) (fun n => c * f n) a m = ‖c‖ * blockGowers (d+1) f a m := by
  have he := integerInterval_reflectsPairSums (3*m+1) 0 m (by omega)
  rw [blockGowers,blockGowers,finiteSupportGowersNorm_eq_restricted he,
    finiteSupportGowersNorm_eq_restricted he,restrictedGowersNorm,restrictedGowersNorm,
    restrictTo_imageExtension,restrictTo_imageExtension]
  let φ := integerCyclicMap (3*m+1)
  let Q := Ico (0:ℤ) m
  have he' : imageExtension φ Q (fun x => c * f (a+x.toNat)) =
      fun z => c * imageExtension φ Q (fun x => f (a+x.toNat)) z := by
    funext z
    rw [imageExtension,imageExtension,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp
  rw [he',gowersNorm_const_mul,mul_div_assoc]

theorem blockGowers_half (d : ℕ) (f : ℕ → ℂ) (a m : ℕ) :
    blockGowers (d+1) (fun n => f n / 2) a m ≤ blockGowers (d+1) f a m := by
  simp_rw [div_eq_inv_mul]
  rw [blockGowers_scale,norm_inv,Complex.norm_ofNat]
  exact mul_le_of_le_one_left (blockGowers_nonneg _ _ _ _) (by norm_num)

theorem global_from_twist_two {Y δ : ℝ} {I : Finset ℕ} {f : ℕ → ℂ} {d : ℕ} {p : Polynomial ℝ}
    (hy : 4 ≤ Y) (hi : InScale Y I) (hδ : 0 < δ) (hf : ∀ n, ‖f n‖ ≤ 2)
    (hp : p.natDegree ≤ d+1) (he : δ*Y ≤ ‖∑ n ∈ I, polyTwist f p n‖) :
    cutLevel d (δ/2) ≤ globalGowers (d+2) f Y := by
  let g := fun n => f n / 2
  have hg (n) : ‖g n‖ ≤ 1 := by
    rw [show g n = f n / 2 from rfl,norm_div,Complex.norm_ofNat]
    linarith [hf n]
  have hn : δ/2 * Y ≤ ‖∑ n ∈ I, polyTwist g p n‖ := by
    have hh : ∀ n, polyTwist g p n = polyTwist f p n / 2 :=
      fun n => div_mul_eq_mul_div _ _ _
    simp only [hh,← sum_div,norm_div,Complex.norm_ofNat]
    linarith
  have h := global_from_twist hy hi (half_pos hδ) hg hp hn
  exact h.trans (by
    unfold globalGowers
    exact blockGowers_half (d+1) f _ _)

end
end AffineElliott
end
