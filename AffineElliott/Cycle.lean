module

public import AffineElliott.Model

/-! # Complete residue system averages and exact Chinese remainder splitting -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {q r n m : ℕ} {f g : ℕ → ℂ}

def cycle (q : ℕ) (f : ℕ → ℂ) : ℂ := (∑ n ∈ range q, f n)/q

theorem periodic_enlarge {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q) (hd : q ∣ r) :
    Function.Periodic f r := by
  obtain ⟨d,rfl⟩ := hd
  simpa only [Nat.cast_id,mul_comm d] using hf.nat_mul d

theorem periodic_mod {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q) (n : ℕ) :
    f (n%q) = f n := by
  have h := periodic_enlarge hf (dvd_mul_right q (n/q)) (n%q)
  rwa [Nat.mod_add_div,eq_comm] at h

theorem periodic_eq {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q)
    (he : n ≡ m [MOD q]) : f n = f m := by
  rw [← periodic_mod hf n,← periodic_mod hf m,show n%q=m%q from he]

theorem periodic_shift_sum {E : Type*} [AddCommGroup E] {f : ℕ → E}
    (hf : Function.Periodic f q) (a : ℕ) :
    ∑ n ∈ range q, f (a+n) = ∑ n ∈ range q, f n := by
  have e := sum_range_add f a q
  rw [add_comm a q,sum_range_add] at e
  have h : ∑ n ∈ range a, f (q+n) = ∑ n ∈ range a, f n :=
    sum_congr rfl fun n _ => by rw [add_comm,hf n]
  rw [h,add_comm] at e
  exact (add_left_cancel e).symm

theorem cycle_shift (hf : Function.Periodic f q) (a : ℕ) :
    cycle q (fun n => f (a+n)) = cycle q f := by rw [cycle,cycle,periodic_shift_sum hf]

theorem periodic_blocks (hf : Function.Periodic f q) (d : ℕ) :
    ∑ n ∈ range (q*d), f n = (d:ℂ) * ∑ n ∈ range q, f n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih,periodic_shift_sum hf,Nat.cast_succ,add_mul,one_mul]

theorem cycle_dvd (hf : Function.Periodic f q) (hr : 0 < r) (hd : q ∣ r) :
    cycle r f = cycle q f := by
  obtain ⟨d,rfl⟩ := hd
  have hq := Nat.pos_of_mul_pos_right hr
  have h₀ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h₁ : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hr).ne'
  rw [cycle,cycle,periodic_blocks hf,Nat.cast_mul]
  field_simp

theorem cycle_Ico (hf : Function.Periodic f q) (hq : 0 < q) (a : ℕ) (hd : q ∣ r) :
    ∑ n ∈ Ico a (a+r), f n = (r:ℂ) * cycle q f := by
  obtain ⟨d,rfl⟩ := hd
  have h₀ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    periodic_shift_sum (periodic_enlarge hf (dvd_mul_right q d)),
    periodic_blocks hf,Nat.cast_mul,cycle]
  field_simp

theorem cycle_norm (hq : 0 < q) (hf : ∀ n, ‖f n‖ ≤ 1) : ‖cycle q f‖ ≤ 1 := by
  rw [cycle,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hq),one_mul]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun n _ => hf n)).trans_eq (by simp))

theorem sum_zmod [NeZero q] (f : ℕ → ℂ) :
    ∑ u : ZMod q, f u.val = ∑ n ∈ range q, f n := by
  refine sum_bij (fun u _ => u.val) (fun u _ => mem_range.mpr (ZMod.val_lt u))
    (fun _ _ _ _ h => ZMod.val_injective q h) ?_ (fun _ _ => rfl)
  exact fun n hn => ⟨n,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]⟩

theorem cycle_crt (hq : 0 < q) (hr : 0 < r) (h : q.Coprime r)
    (hf : Function.Periodic f q) (hg : Function.Periodic g r) :
    cycle (q*r) (fun n => f n * g n) = cycle q f * cycle r g := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  let e := ZMod.chineseRemainder h
  rw [cycle,cycle,cycle,Nat.cast_mul,div_mul_div_comm]
  congr 1
  rw [← sum_zmod,← sum_zmod f,← sum_zmod g]
  let F (v : ZMod q × ZMod r) := f v.1.val * g v.2.val
  calc
    _ = ∑ u : ZMod (q*r), F (e u) := by
      refine sum_congr rfl fun u _ => ?_
      have he : e u = ((u.val : ZMod q),(u.val : ZMod r)) := by
        have ee := map_natCast e u.val
        rw [ZMod.natCast_zmod_val] at ee
        exact ee
      simp only [he,F,ZMod.val_natCast,periodic_mod hf,periodic_mod hg]
    _ = ∑ v, F v := Equiv.sum_comp e.toEquiv F
    _ = _ := by rw [Fintype.sum_prod_type]; simp [F,sum_mul_sum]

end
end AffineElliott
end
