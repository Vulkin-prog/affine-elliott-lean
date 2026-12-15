module

public import AffineElliott.GeneralSite
public import AffineElliott.SiteModel

/-! # Splicing the small part of one argument to the large part of another -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {z y : ℝ} {d n : ℕ}

/-- The small-prime data come from n, the remaining data from d. -/
def splice (z : ℝ) (n d : ℕ) := smooth z n * rough z d

theorem splice_pos (z : ℝ) (hn : 0 < n) (hd : 0 < d) : 0 < splice z n d :=
  mul_pos (parts_pos z hn).1 (parts_pos z hd).2

theorem splice_parts (z : ℝ) (hn : 0 < n) (hd : 0 < d) :
    rough z (splice z n d) = rough z d ∧ smooth z (splice z n d) = smooth z n := by
  rw [splice,mul_comm]
  exact parts_pair (parts_pos z hd).2 (parts_pos z hn).1 (smooth_rough z hd)
    (by rw [smooth_smooth _ _ hn,min_self])

theorem splice_coprime (z : ℝ) (hn : 0 < n) (hd : 0 < d) :
    (smooth z n).Coprime (rough z d) := by
  obtain ⟨hg,he⟩ := splice_parts z hn hd
  exact he ▸ hg ▸ parts_coprime z (splice z n d)

theorem smooth_splice (hz : z ≤ y) (hn : 0 < n) (hd : 0 < d) :
    smooth y (splice z n d) = smooth z n * smooth y (rough z d) := by
  rw [splice,smooth_mul y (parts_pos z hn).1 (parts_pos z hd).2,smooth_smooth y z hn,
    min_eq_right hz]

theorem smooth_ratio (hz : z ≤ y) (hd : 0 < d) :
    smooth y d / smooth z d = smooth y (rough z d) := by
  have h := smooth_splice hz hd hd
  rw [splice,parts_mul _ hd] at h
  exact Nat.div_eq_of_eq_mul_right (parts_pos z hd).1 h

theorem smooth_splice_low (hz : y ≤ z) (hn : 0 < n) (hd : 0 < d) :
    smooth y (splice z n d) = smooth y n := by
  have h := congrArg (smooth y) (splice_parts z hn hd).2
  rwa [smooth_smooth _ _ (splice_pos z hn hd),smooth_smooth _ _ hn,min_eq_left hz] at h

theorem rough_nested (hz : z ≤ y) (hd : 0 < d) : rough y (rough z d) = rough y d := by
  have h := parts_mul y (parts_pos z hd).2
  apply Nat.eq_of_mul_eq_mul_left (parts_pos y hd).1
  rw [parts_mul y hd,show smooth y d = smooth z d * smooth y (rough z d) by
    simpa only [splice,parts_mul _ hd] using smooth_splice hz hd hd,mul_assoc,h,parts_mul z hd]

theorem rough_splice (hz : z ≤ y) (hn : 0 < n) (hd : 0 < d) :
    rough y (splice z n d) = rough y d := by
  rw [← rough_nested hz (splice_pos z hn hd),(splice_parts z hn hd).1,rough_nested hz hd]

theorem NoLargeSquare.splice {W : ℕ} (h : NoLargeSquare W n) (h' : NoLargeSquare W d)
    (z : ℝ) (hn : 0 < n) (hd : 0 < d) : NoLargeSquare W (AffineElliott.splice z n d) :=
  (h.dvd (smooth_dvd hn z)).mul (h'.dvd ⟨_,(parts_mul z hd).symm.trans (mul_comm _ _)⟩)
    (splice_coprime z hn hd)

theorem GeneralSite.value_splice (s : GeneralSite) (hz : z ≤ s.cutoff)
    (hn : 0 < n) (hd : 0 < d) :
    s.value (splice z n d) =
    s.f (smooth z n) * s.f (smooth s.cutoff (rough z d)) * s.B (rough s.cutoff d) := by
  rw [value,marked,positivePart,ite_eq_right (splice_pos z hn hd).ne',
    smooth_splice hz hn hd,rough_splice hz hn hd,s.mult.2.2 _ _ (parts_pos z hn).1
      (parts_pos _ (parts_pos z hd).2).1
      ((splice_coprime z hn hd).of_dvd_right (smooth_dvd (parts_pos z hd).2 _))]

end
end AffineElliott
end
