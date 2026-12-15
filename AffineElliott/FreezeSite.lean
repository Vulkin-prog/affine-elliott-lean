module

public import AffineElliott.ModelChoice
public import AffineElliott.CenteredRows

/-! # Freezing a marked site outside its low primes -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s : GeneralSite} {c : Candidate} {Y D ε z : ℝ} {n : ℕ}

theorem GeneralSite.model_disk (s : GeneralSite) (z : ℝ) (c : Candidate) :
    MultiplicativeDisk (s.model z c.H) := by
  refine ⟨?_,?_,?_⟩
  · rw [s.model_exact _ c.phase one_pos,smooth_one,rough_one,s.mult.1,c.phase.1.1,one_mul]
  · intro n hn
    rw [s.model_exact _ c.phase hn,norm_mul,c.phase.2 _ (parts_pos z hn).2,mul_one]
    exact s.mult.2.1 _ (parts_pos z hn).1
  · intro n m hn hm hnm
    have hc := (hnm.of_dvd_left (smooth_dvd hn z)).of_dvd_right (smooth_dvd hm z)
    rw [s.model_exact _ c.phase (Nat.mul_pos hn hm),s.model_exact _ c.phase hn,
      s.model_exact _ c.phase hm,smooth_mul z hn hm,rough_mul z hn hm,
      s.mult.2.2 _ _ (parts_pos z hn).1 (parts_pos z hm).1 hc,
      c.phase.1.2.2 _ _ (parts_pos z hn).2 (parts_pos z hm).2]
    ring

/-- Keep the original cutoff for the replacement theorem, using its
extended twist both in the intervening range and in the rough test. -/
def GeneralSite.freeze (s : GeneralSite) (z : ℝ) (c : Candidate) : GeneralSite :=
  ⟨s.cutoff, s.model z c.H, c.H, s.model_disk z c, c.phase.1.2.1⟩

theorem GeneralSite.model_high (s : GeneralSite) (c : Candidate) (hn : 0 < n)
    (hs : smooth z n = 1) : s.model z c.H n = c.H n := by
  rw [s.model_exact _ c.phase hn, hs, s.mult.1, one_mul, rough_of_large hn hs]

theorem GeneralSite.freeze_value (c : Candidate) (hz : z ≤ s.cutoff) (hn : 0 < n) :
    (s.freeze z c).value n = s.model z c.H n := by
  have h1 : smooth z (rough s.cutoff n) = 1 := by
    rw [← min_eq_left hz, ← smooth_smooth z s.cutoff (parts_pos s.cutoff hn).2,
      smooth_rough _ hn, smooth_one]
  rw [value, marked, positivePart, ite_eq_right hn.ne']
  change s.model z c.H (smooth s.cutoff n) * c.H (rough s.cutoff n) = _
  rw [← s.model_high c (parts_pos _ hn).2 h1, split_input (s.model_disk z c) _ hn]

/-- No assumption on the prime divisors of the conductor is needed. At
each such prime the Dirichlet character vanishes, so both charges agree. -/
theorem GeneralSite.freeze_distance (s : GeneralSite) (z : ℝ) (c : Candidate) :
    distSq (s.freeze z c).f (twist c.χ c.t) s.cutoff ≤
      distSq s.f (twist c.χ c.t) s.cutoff := by
  unfold distSq
  apply sum_le_sum
  intro p hp
  have hp' : p.Prime := (mem_filter.mp hp).2
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sub_le_sub_left
  change _ ≤ (s.model z c.H p * _).re
  by_cases hz : (p:ℝ) ≤ z
  · rw [s.model_exact z c.phase hp'.pos, smooth_of_le hp'.pos hz, rough_prime z hp',
      ite_eq_right (not_lt.mpr hz), c.phase.1.1, mul_one]
  rw [s.model_high c hp'.pos (by rw [smooth_prime z hp',ite_eq_right hz])]
  by_cases hc : p.Coprime c.q
  · have he : twist c.χ c.t p = c.H p := (fullTwist_unit c.χ c.t hp'.pos hc).symm
    rw [he,c.phase.cancel hp'.pos,Complex.one_re]
    exact (abs_le.mp (disk_inner (s.mult.2.1 _ hp'.pos) (c.phase.1.2.1 _ hp'.pos))).2
  · have h0 := c.χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p c.q).mp hc)
    simp [twist,h0]

theorem Candidate.matchesSite.freeze (h : c.matchesSite s Y D ε) (z : ℝ) :
    c.matchesSite (s.freeze z c) Y D ε :=
  ⟨h.1,(s.freeze_distance z c).trans h.2⟩

theorem GeneralSite.freeze_splice (c : Candidate) (hz : z ≤ s.cutoff) (hn : 0 < n)
    {d : ℕ} (hd : 0 < d) :
    (s.freeze z c).spliced z c.H n d = s.model z c.H n := by
  have hs := splice_pos z hn hd
  rw [spliced, freeze_value c hz hs, s.model_exact z c.phase hs, spliceTwist,
    (splice_parts z hn hd).1, (splice_parts z hn hd).2, s.model_exact z c.phase hn]
  calc
    _ = s.f (smooth z n) * c.H (rough z n) * (c.H (rough z d) * conj (c.H (rough z d))) := by ring
    _ = _ := by rw [c.phase.cancel (parts_pos z hd).2,mul_one]

theorem GeneralSite.freeze_approx (c : Candidate) (Y : ℝ) (hz : z ≤ s.cutoff) (hn : 0 < n) :
    (s.freeze z c).approx Y z c.H n = floorRatio Y * s.model z c.H n := by
  rw [(s.freeze z c).approx_splice Y hz c.phase hn,
    sum_congr rfl (g:=fun _ => s.model z c.H n) (fun _ hd =>
      freeze_splice c hz hn (mem_Ioc.mp hd).1),sum_const,Nat.card_Ioc,Nat.sub_zero,
    nsmul_eq_mul,floorRatio,div_mul_eq_mul_div]

theorem conjChoice_floorRatio (e : Bool) (Y : ℝ) :
    conjChoice e (floorRatio Y) = floorRatio Y := by
  rw [floorRatio,map_div₀,map_natCast,conjChoice_map_real]

def GeneralSite.variant (s : GeneralSite) (z : ℝ) (c : Candidate) (e r : Bool) :=
  (if r then s else s.freeze z c).choose e

def GeneralSite.prefactor (s : GeneralSite) (Y z : ℝ) (c : Candidate) (e r : Bool) :=
  if r then (1:ℂ) else conjChoice e (s.amplitude Y z c.H)

theorem GeneralSite.variant_eq (s : GeneralSite) (c : Candidate) (e r : Bool) (z : ℝ) :
    (s.variant z c e r).cutoff = s.cutoff := by cases r <;> rfl

theorem Candidate.matchesSite.variant (h : c.matchesSite s Y D ε) (z : ℝ) (e r : Bool) :
    (c.choose e).matchesSite (s.variant z c e r) Y D ε := by
  cases r
  · exact (h.freeze z).choose e
  · exact h.choose e

theorem GeneralSite.prefactor_bound (c : Candidate) (e r : Bool) (hY : 0 < Y)
    (hz : z ≤ s.cutoff) : ‖s.prefactor Y z c e r‖ ≤ 1 := by
  unfold prefactor
  split
  · exact norm_one.le
  rw [conjChoice_norm]
  exact s.amplitude_bound hY hz c.phase

theorem GeneralSite.variant_scale (c : Candidate) (e r : Bool) (Y : ℝ)
    (hz : z ≤ s.cutoff) (hn : 0 < n) :
    conjChoice e (if r then s.value n else s.approx Y z c.H n) =
      s.prefactor Y z c e r * (s.variant z c e r).value n ∧
    s.prefactor Y z c e r * (s.variant z c e r).approx Y z (c.choose e).H n =
      (if r then 1 else floorRatio Y) * conjChoice e (s.approx Y z c.H n) := by
  cases r with
  | true =>
    simp [variant,prefactor,choose_value,choose_approx c e Y hz hn]
  | false =>
    simp only [variant,prefactor,Bool.false_eq_true,↓reduceIte,choose_value,freeze_value c hz hn,
      choose_approx (s:=s.freeze z c) c e Y hz hn,freeze_approx c Y hz hn, map_mul,
      conjChoice_floorRatio]
    rw [approx,positivePart,ite_eq_right hn.ne', map_mul]
    constructor
    · rfl
    · ring

end
end AffineElliott
end
