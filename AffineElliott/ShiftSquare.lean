module

public import AffineElliott.Cells

/-! # A finite van der Corput inequality with a prescribed shift grid -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {I : Finset ℕ} {X E : ℝ} {H W N j i : ℕ} {f : ℕ → ℂ}

theorem square_norm_sum (N : ℕ) (g : ℕ → ℂ) :
    ‖∑ n ∈ range N, g n‖^2 ≤ N * ∑ n ∈ range N, ‖g n‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
  simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ))
    (fun n => ‖g n‖)

def rowPair (N : ℕ) (F : ℕ → ℕ → ℂ) (i j : ℕ) :=
  ∑ n ∈ range N, F i n * conj (F j n)

theorem rowPair_symm (N : ℕ) (F : ℕ → ℕ → ℂ) (i j : ℕ) :
    ‖rowPair N F i j‖ = ‖rowPair N F j i‖ := by
  rw [← RCLike.norm_conj (rowPair N F j i)]
  simp [rowPair,map_sum,map_mul,mul_comm]

theorem rowPair_bound (N H : ℕ) (F : ℕ → ℕ → ℂ) :
    ‖∑ i ∈ range H, ∑ n ∈ range N, F i n‖^2 ≤
      N * ∑ i ∈ range H, ∑ j ∈ range H, ‖rowPair N F i j‖ := by
  rw [sum_comm]
  apply (square_norm_sum _ _).trans
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have he : ((∑ n ∈ range N, ‖∑ i ∈ range H, F i n‖^2 : ℝ):ℂ) =
      ∑ i ∈ range H, ∑ j ∈ range H, rowPair N F i j := by
    simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul,mul_sum]
    rw [sum_comm (s:=range H) (t:=range H),sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_comm]; rfl
  have hr := congrArg Complex.re he
  rw [Complex.ofReal_re] at hr
  rw [hr,Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.re_sum]
  exact sum_le_sum fun _ _ => Complex.re_le_norm _

def shifted (I : Finset ℕ) (f : ℕ → ℂ) (W i n : ℕ) :=
  if n+i*W ∈ I then f (n+i*W) else 0

def shiftSum (I : Finset ℕ) (f : ℕ → ℂ) (h : ℕ) :=
  ∑ n ∈ overlap I h, f (n+h) * conj (f n)

theorem full_shift {g : ℕ → ℂ} {h : ℕ} (hi : InScale X I) (hN : 2*X < N) (hh : (h:ℝ) ≤ X) :
    (∑ n ∈ range N, if n+h ∈ I then g (n+h) else 0) = ∑ n ∈ I, g n := by
  symm
  have hl (n) (hn : n ∈ I) : h ≤ n ∧ n < N :=
    ⟨Nat.cast_le.mp (hh.trans (hi.2 n hn).1),Nat.cast_lt.mp ((hi.2 n hn).2.trans_lt hN)⟩
  refine sum_of_injOn (fun n => n-h) ?_ ?_ ?_ ?_
  · intro i hi j hj e
    have hi' := (hl i hi).1
    have hj' := (hl j hj).1
    dsimp only at e
    omega
  · exact fun n hn => mem_range.mpr ((Nat.sub_le _ _).trans_lt (hl _ hn).2)
  · intro n hn he
    exact ite_eq_right fun h => he ⟨_,h,Nat.add_sub_cancel _ _⟩
  · intro n hn
    rw [Nat.sub_add_cancel (hl n hn).1,ite_eq_left hn]

theorem shift_pair (hi : InScale X I) (hN : 2*X < N) (hj : (↑(j*W):ℝ) ≤ X)
    (he : j ≤ i) :
    rowPair N (shifted I f W) i j = shiftSum I f ((i-j)*W) := by
  let h := (i-j)*W
  have e : i*W = j*W+h := by rw [← Nat.add_mul,Nat.add_sub_of_le he]
  let g := fun n => if n+h ∈ I then f (n+h) * conj (f n) else 0
  rw [shiftSum,overlap,sum_filter]
  apply Eq.trans _ (full_shift (g:=g) hi hN hj)
  refine sum_congr rfl fun n _ => ?_
  simp only [shifted,e,← add_assoc,g]
  split_ifs <;> simp_all

theorem shift_zero (hi : InScale X I) (hx : 1 ≤ X) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖shiftSum I f 0‖ ≤ 2*X := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
  · intro n _
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
  simpa [overlap] using hi.card_le hx

theorem shift_square (hi : InScale X I) (hx : 1 ≤ X) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hH : 0 < H) (hW : (↑(H*W):ℝ) ≤ X) (hE : 0 ≤ E)
    (hs : ∀ h : ℕ, 0 < h → h ≤ H → ‖shiftSum I f (h*W)‖ ≤ E) :
    ‖∑ n ∈ I, f n‖^2 ≤ 3*X * (2*X/H + E) := by
  let N := ⌊2*X⌋₊+1
  let F := shifted I f W
  have hn : 2*X < N := by simpa [N] using Nat.lt_floor_add_one (2*X)
  have hn' : (N:ℝ) ≤ 3*X := by
    unfold N
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*X by linarith)]
  have h (i) (hi : i ∈ range H) : (↑(i*W):ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_right W (mem_range.mp hi).le)).trans hW
  have ha : (∑ i ∈ range H, ∑ n ∈ range N, F i n) = (H:ℂ) * ∑ n ∈ I, f n := by
    rw [← nsmul_eq_mul,← card_range H,← sum_const,card_range]
    exact sum_congr rfl fun i hi' => full_shift hi hn (h i hi')
  have hb (i j) (hi' : i ∈ range H) (hj' : j ∈ range H) (hij : j < i) :
      ‖rowPair N F i j‖ ≤ E := by
    rw [show F = shifted I f W from rfl,shift_pair hi hn (h j hj') hij.le]
    exact hs _ (Nat.sub_pos_of_lt hij) ((Nat.sub_le _ _).trans (mem_range.mp hi').le)
  have hc (i) (he : i ∈ range H) :
      (∑ j ∈ range H, ‖rowPair N F i j‖) ≤ 2*X + H*E := by
    have hu : ∑ j ∈ range H, ‖rowPair N F i j‖ ≤
        ∑ j ∈ range H, ((if j=i then 2*X else 0) + E) := by
      refine sum_le_sum fun j hj => ?_
      split
      next e =>
        subst j
        rw [show F = shifted I f W from rfl,shift_pair hi hn (h i he) le_rfl,
          Nat.sub_self,zero_mul]
        exact (shift_zero hi hx hf).trans (le_add_of_nonneg_right hE)
      next e =>
        rw [zero_add]
        rcases lt_or_gt_of_ne e with h₁|h₁
        · exact hb _ _ he hj h₁
        rw [rowPair_symm]
        exact hb _ _ hj he h₁
    simpa [sum_add_distrib,he,nsmul_eq_mul] using hu
  have ht := rowPair_bound N H F
  rw [ha,norm_mul,Complex.norm_natCast,mul_pow] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ)^2 by positivity)
  apply ht.trans
  apply (mul_le_mul hn' (sum_le_card_nsmul _ _ _ hc) (by positivity)
    (by linarith)).trans_eq
  rw [card_range,nsmul_eq_mul]
  field_simp

end
end AffineElliott
end
