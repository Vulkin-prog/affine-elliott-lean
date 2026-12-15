module

public import AffineElliott.StretchCubes

/-! # Periodic extension and the exact prefix of an affine reading -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open OAI.Erdos3
namespace Stretch
variable {a l m t d M : ℕ} {b : ℤ} {f w : ℕ → ℂ}

def front (l t : ℕ) (F : ℕ → ℂ) (n : ℕ) := if n < l+t then F n else 0

def readAt (a : ℕ) (b : ℤ) (f w : ℕ → ℂ) (n : ℕ) := f (lin a b n) * w n

def periodic (f w : ℕ → ℂ) (n : ℕ) := f n * w n

theorem lin_add (hl : 0 < lin a b l) (x : ℕ) : lin a b (l+x) = lin a b l + a*x := by
  apply Nat.cast_injective (R:=ℤ)
  have hi := hl.trans_le (lin_mono a b (Nat.le_add_right l x))
  rw [lin_pos_eq hi,Nat.cast_add,Nat.cast_add,lin_pos_eq hl,Nat.cast_mul]
  ring

/-- A weighted progression inside the block equals a periodic multiple of
the original sequence on the image interval, with zeros off the image. -/
theorem prefix_transport (ha : 0 < a) (hl : 0 < lin a b l) (hw : Weight M w)
    (ht : 0 < t) (ht' : t ≤ m) (d : ℕ) (f : ℕ → ℂ) :
    coeff d * blockGowers (d+1) (front l t (readAt a b f w)) l m ^ (2^(d+1)) ≤
      (a:ℝ)^(d+2) * blockGowers (d+1) (periodic f (progressionWeight a b M w))
        (lin a b l) (a*t) ^ (2^(d+1)) := by
  apply transport ha ht ht'
  · intro x _ hx
    exact ite_eq_right (by omega)
  · intro x hx
    rw [mem_Ico] at hx
    have hp := hl.trans_le (lin_mono a b (Nat.le_add_right l x.toNat))
    rw [front,ite_eq_left (by omega),readAt,periodic,Int.toNat_mul (by positivity) hx.1,
      Int.toNat_natCast,← lin_add hl,progression_value ha hw hp]
  intro y hy hne
  have hy' := (mem_Ico.mp hy).1
  have hn : ¬ (a:ℤ) ∣ ((lin a b l + y.toNat:ℕ):ℤ)-b := by
    rw [Nat.cast_add,lin_pos_eq hl,Int.toNat_of_nonneg hy',add_right_comm,add_sub_cancel_right]
    exact fun h => hne ((dvd_add_right (dvd_mul_right _ _)).mp h)
  rw [periodic,progressionWeight,ite_eq_right hn,mul_zero]

theorem rule {p : ℕ} (he : (p:ZMod M) = 1) (hw : Weight M w) (hf : PrimeRule f p) :
    PrimeRule (periodic f w) p := by
  obtain ⟨ω,hω,h⟩ := hf
  refine ⟨ω,hω,fun n hn hn' => ?_⟩
  have hm : (p*n)%M = n%M := (ZMod.natCast_eq_natCast_iff ..).mp (by
    rw [Nat.cast_mul,he,one_mul])
  have h' : w (p*n) = w n := by rw [← hw.1.map_mod_nat (p*n),hm,hw.1.map_mod_nat]
  rw [periodic,periodic,h _ hn hn',h',mul_assoc]

theorem quiet {q : ℕ} {R : ℝ} (hq : 0 < q) (hM : 0 < M) (hw : Weight M w)
    (hc : FH.quiet f l m (q*M) R) :
    FH.quiet (periodic f w) l m q ((q*M:ℕ)*R) := by
  intro u v hu hv hv' t ht
  let S := (Ico u v).filter fun n => n%q = t
  have hm : ∀ x ∈ S, x % (q*M) ∈ range (q*M) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (mul_pos hq hM))
  rw [← sum_fiberwise_of_maps_to hm]
  apply (norm_sum_le _ _).trans
  have hr : 0 ≤ R := by simpa using hc l l le_rfl le_rfl (Nat.le_add_right l m) 0 (mul_pos hq hM)
  suffices ∀ j ∈ range (q*M), ‖∑ n ∈ S with n%(q*M) = j, periodic f w n‖ ≤ R by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ this
  intro j hj
  have e : S.filter (fun n => n%(q*M) = j) =
      if j%q = t then (Ico u v).filter (fun n => n%(q*M) = j) else ∅ := by
    ext n
    by_cases h : n%(q*M) = j
    · have hi : n%q = j%q := by rw [← h,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
      split <;> simp_all only [S,mem_filter,and_true,notMem_empty,and_false]
    split <;> simp [S,h]
  rw [e]
  split
  · have hp := periodic_enlarge hw.1 (dvd_mul_left M q)
    have h : (∑ n ∈ Ico u v with n%(q*M) = j, periodic f w n) =
        (∑ n ∈ Ico u v with n%(q*M) = j, f n) * w j := by
      rw [sum_mul]
      exact sum_congr rfl fun n hn => by
        rw [periodic,← hp.map_mod_nat n,(mem_filter.mp hn).2]
    rw [h,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw.2 _)).trans
      (hc u v hu hv hv' _ (mem_range.mp hj))
  simpa using hr

end Stretch

end
end AffineElliott
end
