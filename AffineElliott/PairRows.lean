module

public import AffineElliott.PairForms
public import AffineElliott.WindowCapture

/-! # Reindexing both tails and their periodic weights on the common support -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Paired
variable {k p q M d : ℕ} {a : Fin (k+1) → ℕ} {b : Fin (k+1) → ℤ}
    {X Y K ε α : ℝ} {w : ℕ → ℂ}

def tailRow (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (F : Fin k → ℕ → ℂ)
    (w : ℕ → ℂ) := siteRow (fun j => a j.succ) (fun j => b j.succ) F w

theorem split (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (F : Fin (k+1) → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) :
    siteRow a b F w n = Katai.row (a 0) (b 0) (F 0) (tailRow a b (fun j => F j.succ) w) n := by
  rw [siteRow,Fin.prod_univ_succ,Katai.row,tailRow,siteRow]
  ring

def mask (X : ℝ) (F : ℕ → ℂ) (n : ℕ) := if n ∈ closedDyad X then F n else 0

theorem mask_bounds {F : ℕ → ℂ} (h : ∀ n, ‖F n‖ ≤ 1) (X : ℝ) :
    (∀ n, ‖mask X F n‖ ≤ 1) ∧ (∀ n, n ∉ closedDyad X → mask X F n = 0) := by
  refine ⟨fun n => ?_,fun n hn => ite_eq_right hn⟩
  unfold mask
  split
  · exact h n
  simp

theorem mask_global {a : ℕ} {b : ℤ} (F G : ℕ → ℂ) (hx : 4 ≤ X) (d : ℕ) :
    globalGowers d (Katai.row a b F (mask X G)) X = globalGowers d (Katai.row a b F G) X := by
  apply blockGowers_congr
  intro n hn
  rw [← closedDyad_eq hx] at hn
  simp [Katai.row,mask,hn]

def pull (M r : ℕ) (c : ℤ) (w : ℕ → ℂ) (n : ℕ) :=
  w ((((r:ℤ)*n+c) % M).toNat)

theorem pull_weight (hw : Weight M w) (r : ℕ) (c : ℤ) : Weight M (pull M r c w) := by
  refine ⟨fun n => ?_,fun n => hw.2 _⟩
  unfold pull
  rw [Nat.cast_add,mul_add,add_right_comm,Int.add_mul_emod_self_right]

theorem pull_value (hw : Weight M w) {r n : ℕ} {c : ℤ} (hn : 0 < lin r c n) :
    pull M r c w n = w (lin r c n) := by
  rw [pull,← lin_pos_eq hn,← Int.natCast_emod,Int.toNat_natCast,hw.1.map_mod_nat]

def weight (M A : ℕ) (B : ℤ) (p q : ℕ) (w : ℕ → ℂ) (n : ℕ) :=
  pull M p (primeOffset A B p) w n * conj (pull M q (primeOffset A B q) w n)

theorem weight_ok (hw : Weight M w) (A : ℕ) (B : ℤ) (p q : ℕ) :
    Weight M (weight M A B p q w) := by
  have hp := pull_weight hw p (primeOffset A B p)
  have hq := pull_weight hw q (primeOffset A B q)
  constructor
  · intro x
    rw [weight,weight,hp.1 x,hq.1 x]
  intro x
  rw [weight,norm_mul,RCLike.norm_conj]
  exact disk_weight_mul (hp.2 _) (norm_nonneg _) (hq.2 _)

def mix (F : Bool → Fin k → ℕ → ℂ) (j : Fin (2*k)) (n : ℕ) :=
  conjChoice (index k j).1 (F (index k j).1 (index k j).2 n)

theorem at_arg (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) {n : ℕ}
    (hp : 0 < primeArg (a 0) (b 0) p n) (hq : 0 < primeArg (a 0) (b 0) q n)
    (j : Fin (2*k)) :
    lin (slope a p q j) (shift a b p q j) n =
      lin (a (index k j).2.succ) (b (index k j).2.succ)
        (primeArg (a 0) (b 0) (side p q (index k j).1) n) := by
  have he := side_cases (P:=fun r => 0 < primeArg (a 0) (b 0) r n) hp hq (index k j).1
  unfold primeArg at he ⊢
  unfold slope shift
  unfold lin
  rw [Nat.cast_mul,Int.toNat_of_nonneg (by unfold lin at he;omega)]
  ring_nf

theorem mix_row (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (hw : Weight M w)
    (F : Bool → Fin k → ℕ → ℂ) {n : ℕ} (hp : 0 < primeArg (a 0) (b 0) p n)
    (hq : 0 < primeArg (a 0) (b 0) q n) :
    siteRow (slope a p q) (shift a b p q) (mix F) (weight M (a 0) (b 0) p q w) n =
      tailRow a b (F false) w (primeArg (a 0) (b 0) p n) *
        conj (tailRow a b (F true) w (primeArg (a 0) (b 0) q n)) := by
  simp only [siteRow,mix,at_arg a b hp hq]
  rw [spread_product (index k) (fun e j => conjChoice e (F e j
    (lin (a j.succ) (b j.succ) (primeArg (a 0) (b 0) (side p q e) n)))),Fintype.prod_bool]
  simp only [weight,pull_value hw hp,pull_value hw hq,side,Bool.false_eq_true,↓reduceIte,
    conjChoice_false,conjChoice_true,tailRow,siteRow,primeArg,map_prod,map_mul]
  ring

def both (s : Fin k → GeneralSite) (j : Fin (2*k)) :=
  (s (index k j).2).choose (index k j).1

theorem both_row (a : Fin (k+1) → ℕ) (b : Fin (k+1) → ℤ) (hw : Weight M w)
    (s : Fin k → GeneralSite) {n : ℕ} (hx : 0 < X)
    (hp : primeArg (a 0) (b 0) p n ∈ closedDyad X)
    (hq : primeArg (a 0) (b 0) q n ∈ closedDyad X) :
    markedRow (slope a p q) (shift a b p q) (fun j => (both s j).trim Y)
        (weight M (a 0) (b 0) p q w) n =
      doubleRow (a 0) (b 0) p q (mask X (tailRow a b (fun j => (s j).value) w)) n := by
  have hp' := Nat.cast_pos.mp (hx.trans_le ((closedDyad_inScale hx.le).2 _ hp).1)
  have hq' := Nat.cast_pos.mp (hx.trans_le ((closedDyad_inScale hx.le).2 _ hq).1)
  simp only [markedRow,GeneralSite.trim_value,doubleRow,mask,ite_eq_left hp,ite_eq_left hq]
  rw [← mix_row a b hw (fun _ j => (s j).value) hp' hq']
  simp only [siteRow,both,mix,GeneralSite.choose_value]

end Paired

end
end AffineElliott
end
