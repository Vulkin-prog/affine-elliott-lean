module

public import AffineElliott.SparseCubes
public import AffineElliott.BlockCycle

/-! # Prime-power readings on affine forms

Keep the whole prime power at each site, without any assumption of complete
multiplicativity. Off the roots of the forms all these readings equal one.
-/
open Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
namespace AffineElliott.Fibre
@[expose] public section

variable {k p n : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {f : ℕ → ℂ} {F : Fin k → ℕ → ℂ}

def power (p : ℕ) (f : ℕ → ℂ) (n : ℕ) := f (p^n.factorization p)

theorem power_disk (hp : p.Prime) (hf : MultiplicativeDisk f) :
    MultiplicativeDisk (power p f) := by
  refine ⟨by simp [power,hf.1], fun _ _ => hf.2.1 _ (pow_pos hp.pos _), ?_⟩
  intro m n hm hn hc
  unfold power
  rw [Nat.factorization_mul hm.ne' hn.ne',add_apply]
  by_cases he : p ∣ m
  · have he' : ¬p ∣ n := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left he)
    rw [Nat.factorization_eq_zero_of_not_dvd he',add_zero,pow_zero,hf.1,mul_one]
  · rw [Nat.factorization_eq_zero_of_not_dvd he,zero_add,pow_zero,hf.1,one_mul]

theorem power_stable (hp : p.Prime) (hf : MultiplicativeDisk f) :
    StableAt p (power p f) := by
  refine ⟨power_disk hp hf,fun J n _ hn hcap => ?_⟩
  let q := p^(J+3)
  let m := n%q + q
  have hq : 0 < q := pow_pos hp.pos _
  have hm : 0 < m := Nat.add_pos_right _ hq
  have h : n ≡ m [MOD q] := by simp [m,Nat.ModEq]
  have e (i : ℕ) (hi : i ≤ J+2) : i ≤ n.factorization p ↔ i ≤ m.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hn.ne',← hp.pow_dvd_iff_le_factorization hm.ne']
    exact h.dvd_iff (pow_dvd_pow _ (by omega : i ≤ J+3))
  have hn' := hcap p (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at hn'
  have hm' := mt (e _ le_rfl).mpr hn'
  have he : m.factorization p = n.factorization p :=
    le_antisymm ((e _ (by omega : m.factorization p ≤ J+2)).mpr le_rfl)
      ((e _ (by omega : n.factorization p ≤ J+2)).mp le_rfl)
  change f (p^m.factorization p) = _
  rw [he]
  rfl

def test (a : Fin k → ℕ) (b : Fin k → ℤ) (p J : ℕ) (F : Fin k → ℕ → ℂ) :=
  periodicProduct (p^(J+3)) a b (fun _ => 1) (fun j => capWeight p J (power p (F j)))

theorem test_weight (a : Fin k → ℕ) (b : Fin k → ℤ) (hp : p.Prime)
    (hF : ∀ j, MultiplicativeDisk (F j)) (J : ℕ) :
    Weight (p^(J+3)) (test a b p J F) := by
  exact product_disk (Weight.unit _) (fun j =>
    lift_disk (pow_pos hp.pos _) (power_disk hp (hF j)).2.1) a b

theorem test_sparse (hp : p.Prime) (ha : ∀ j, ¬p ∣ a j)
    (hF : ∀ j, MultiplicativeDisk (F j)) (b : Fin k → ℤ) (J : ℕ) :
    Sparse p k (test a b p J F) := by
  let : Fact p.Prime := ⟨hp⟩
  let q := p^(J+3)
  have hq : 0 < q := pow_pos hp.pos _
  have hd : p ∣ q := dvd_pow_self _ (by omega : J+3 ≠ 0)
  refine affine_sparse (a:=fun j => (a j : ZMod p)) (b:=fun j => (b j : ZMod p))
    (fun j => mt (ZMod.natCast_eq_zero_iff _ _).mp (ha j)) fun n hn => ?_
  rw [test,periodicProduct,one_mul]
  refine prod_eq_one fun j _ => ?_
  let x := residueArg q (a j) (b j) n
  have he : (x : ZMod p) = (a j : ZMod p)*n + b j := by
    have h := congrArg (ZMod.castHom hd (ZMod p)) (residue_cast hq (a j) (b j) n)
    simpa only [map_natCast,map_add,map_mul,map_intCast] using h
  have h₀ : ¬p ∣ x := by
    rw [← ZMod.natCast_eq_zero_iff,he]
    exact hn j
  have h₁ : x ≡ x%q+q [MOD q] := by simp [Nat.ModEq]
  have h₂ := mt (h₁.dvd_iff hd).mpr h₀
  change F j (p^(x%q+q).factorization p) = 1
  rw [Nat.factorization_eq_zero_of_not_dvd h₂,pow_zero,(hF j).1]

theorem test_average (a : Fin k → ℕ) (b : Fin k → ℤ) (p J : ℕ)
    (F : Fin k → ℕ → ℂ) :
    cycle (p^(J+3)) (test a b p J F) =
      blockAverage a b 1 p J (fun _ => 1) (fun j => power p (F j)) := by
  simp only [blockAverage,capPeriod,one_mul,test]

end
end AffineElliott.Fibre
end
