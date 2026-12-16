module

public import AffineElliott.Cycle
public import AffineElliott.FibreCubes

/-! # Replacing a product over coprime moduli by its scalar part on complete cubes

An additive term of period Q is allowed throughout. In particular taking it to
be minus the predicted mean times the small-prime weight gives the centred
estimate without expanding all subsets of the vertices.
-/
open Finset OAI.Erdos3
open scoped BigOperators
noncomputable section
namespace AffineElliott.Fibre
@[expose] public section

variable {Q q s : ℕ} {u v t : ℕ → ℂ} {δ : ℝ}

def moment (s q : ℕ) (u : ℕ → ℂ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    gowersMoment s (fun x : ZMod q => u x.val)

def deviation (q : ℕ) (t : ℕ → ℂ) : ℝ :=
  (∑ n ∈ range q, ‖t n - 1‖) / q

theorem moment_eq [NeZero q] (s : ℕ) (u : ℕ → ℂ) :
    moment s q u = gowersMoment s (fun x : ZMod q => u x.val) := by
  simp only [moment,dite_eq_right (NeZero.ne q)]

theorem expect_cycle [NeZero q] (t : ℕ → ℂ) :
    (𝔼 y : ZMod q, t y.val) = cycle q t := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,sum_zmod,cycle]

theorem expect_deviation [NeZero q] (t : ℕ → ℂ) :
    (𝔼 y : ZMod q, ‖t y.val - 1‖) = deviation q t := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,deviation]
  congr 1
  refine sum_bij (fun u _ => u.val) (fun u _ => mem_range.mpr (ZMod.val_lt u))
    (fun _ _ _ _ h => ZMod.val_injective q h) ?_ (fun _ _ => rfl)
  exact fun n hn => ⟨n,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]⟩

theorem centred [NeZero q] (t : ℕ → ℂ) :
    (𝔼 y : ZMod q, ‖t y.val - cycle q t‖) ≤ 2 * deviation q t := by
  have h : ‖(1:ℂ) - cycle q t‖ ≤ deviation q t := by
    rw [norm_sub_rev,← expect_cycle,← expect_deviation]
    have e : (𝔼 y : ZMod q, t y.val) - 1 = 𝔼 y : ZMod q, (t y.val - 1) := by
      rw [expect_sub_distrib,Fintype.expect_const]
    rw [e]
    exact RCLike.norm_expect_le (K:=ℂ)
  refine (expect_le_expect (s:=univ) fun y _ => norm_sub_le_norm_sub_add_norm_sub
    (t y.val) 1 (cycle q t)).trans ?_
  rw [expect_add_distrib,expect_deviation,Fintype.expect_const,two_mul]
  exact add_le_add le_rfl h

/-- One Chinese remainder step. The order need not be positive here. -/
theorem one (s : ℕ) (hQ : 0 < Q) (hq : 0 < q) (hc : Q.Coprime q)
    (hu : Weight Q u) (hv : Weight Q v) (ht : Weight q t) (hd : deviation q t ≤ δ) :
    ‖moment s (Q*q) (fun n => u n + v n * t n) -
      moment s Q (fun n => u n + v n * cycle q t)‖ ≤ cost s 2 * (2*δ)^2 := by
  let : NeZero Q := ⟨hQ.ne'⟩
  let : NeZero q := ⟨hq.ne'⟩
  let e := ZMod.chineseRemainder hc
  let f (z : ZMod Q × ZMod q) := u z.1.val + v z.1.val * t z.2.val
  let g (x : ZMod Q) := u x.val + v x.val * cycle q t
  rw [moment_eq,moment_eq,moment_equiv s e.toAddEquiv _ f]
  · apply average_exact (g:=g)
    · intro z
      apply (norm_add_le _ _).trans
      rw [norm_mul,show (2:ℝ) = 1+1 by norm_num]
      exact add_le_add (hu.2 _) ((mul_le_of_le_one_left (norm_nonneg _) (hv.2 _)).trans (ht.2 _))
    · intro x
      simp only [f,g,expect_add_distrib,Fintype.expect_const,← mul_expect,expect_cycle]
    · intro x
      refine (expect_le_expect (g:=fun y : ZMod q => ‖t y.val - cycle q t‖)
        fun y _ => ?_).trans ((centred t).trans (by gcongr))
      simp only [f,g,add_sub_add_left_eq_sub,← mul_sub,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hv.2 _)
  · intro z
    have he : e z = ((z.val : ZMod Q),(z.val : ZMod q)) := by
      have ee := map_natCast e z.val
      rw [ZMod.natCast_zmod_val] at ee
      exact ee
    change u z.val + v z.val * t z.val = f (e z)
    simp only [he,f,ZMod.val_natCast,periodic_mod hu.1,periodic_mod hv.1,periodic_mod ht.1]

variable {P : Finset ℕ} {m : ℕ → ℕ} {T : ℕ → ℕ → ℂ} {D : ℕ → ℝ}

theorem combine (hv : Weight Q v) (ht : ∀ p ∈ P, Weight (m p) (T p)) :
    Weight (Q*∏ p ∈ P, m p) (fun n => v n * ∏ p ∈ P, T p n) := by
  constructor
  · intro n
    dsimp
    rw [periodic_enlarge hv.1 (dvd_mul_right _ _) n]
    congr 1
    exact prod_congr rfl fun p hp =>
      periodic_enlarge (ht p hp).1 ((dvd_prod_of_mem m hp).trans (dvd_mul_left _ _)) n
  · intro n
    rw [norm_mul,norm_prod]
    exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (hv.2 _)).trans
      (prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => (ht p hp).2 _)

/-- Each modulus can have its own prime-power depth. -/
theorem product (s : ℕ) (hQ : 0 < Q) (hu : Weight Q u) (hv : Weight Q v)
    (hm : ∀ p ∈ P, 0 < m p) (hc : ∀ p ∈ P, Q.Coprime (m p))
    (hp : ∀ p ∈ P, ∀ r ∈ P, p ≠ r → (m p).Coprime (m r))
    (ht : ∀ p ∈ P, Weight (m p) (T p)) (hd : ∀ p ∈ P, deviation (m p) (T p) ≤ D p) :
    ‖moment s (Q*∏ p ∈ P, m p) (fun n => u n + v n * ∏ p ∈ P, T p n) -
      moment s Q (fun n => u n + v n * ∏ p ∈ P, cycle (m p) (T p))‖ ≤
      cost s 2 * ∑ p ∈ P, (2*D p)^2 := by
  induction P using Finset.induction_on generalizing v with
  | empty => simp
  | @insert p P hn ih =>
    have h (i) (hi : i ∈ P) : i ∈ insert p P := mem_insert_of_mem hi
    have he : p ∈ insert p P := mem_insert_self _ _
    let A := ∏ i ∈ P, m i
    let c := cycle (m p) (T p)
    let w := fun n => v n * c
    have hw : Weight Q w := by
      refine ⟨fun n => congrArg (· * c) (hv.1 n),fun n => ?_⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv.2 _)).trans
        (cycle_norm (hm p he) (ht p he).2)
    have q : 0 < Q*A := Nat.mul_pos hQ (prod_pos fun i hi => hm i (h i hi))
    have cp : (Q*A).Coprime (m p) :=
      (hc p he).mul_left (Nat.coprime_prod_left_iff.mpr fun i hi =>
        hp i (h i hi) p he fun h' => hn (h' ▸ hi))
    have h₁ := one s q (hm p he) cp
      (u:=u) ⟨periodic_enlarge hu.1 (dvd_mul_right _ _),hu.2⟩
      (combine hv (fun i hi => ht i (h i hi))) (ht p he) (hd p he)
    have h₂ := ih hw (fun i hi => hm i (h i hi)) (fun i hi => hc i (h i hi))
      (fun i hi j hj => hp i (h i hi) j (h j hj)) (fun i hi => ht i (h i hi))
      (fun i hi => hd i (h i hi))
    simp only [prod_insert hn,sum_insert hn,mul_add]
    rw [show Q*(m p * ∏ i ∈ P, m i) = Q*A*m p by unfold A; ring]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (moment s (Q*A) (fun n => u n + w n * ∏ i ∈ P, T i n)) _).trans (add_le_add ?_ ?_)
    · simpa only [w,c,mul_assoc,mul_comm,mul_left_comm] using h₁
    · simpa only [w,c,A,mul_assoc] using h₂

end
end AffineElliott.Fibre
end
