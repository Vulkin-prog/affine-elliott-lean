module

public import AffineElliott.ArithmeticCubes
public import AffineElliott.CandidateSeparation

/-! # Removing the archimedean twist to sample the exact arithmetic factor -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {z Y x : ℝ} {W : ℕ}

def Candidate.flat (c : Candidate) : Candidate :=
  ⟨c.q,c.pos,c.χ,c.primitive,0⟩

theorem Candidate.flat_H (c : Candidate) :
    c.flat.H = extendedChar c.χ := by
  funext n
  simp [Candidate.flat,Candidate.H,fullTwist,arch]

/-- The auxiliary cutoff Y may be chosen arbitrarily large after z.
Use the same multiplicative function on the small and rough parts. -/
def GeneralSite.flatSite (s : GeneralSite) (c : Candidate) (z Y : ℝ) : GeneralSite :=
  ⟨Y,s.finitePart c z,s.finitePart c z,s.finite_disk c z,(s.finite_disk c z).2.1⟩

theorem GeneralSite.flat_value (s : GeneralSite) (c : Candidate) (z Y : ℝ) :
    (s.flatSite c z Y).value = positivePart (s.finitePart c z) := by
  funext n
  by_cases he : n = 0
  · simp [GeneralSite.value,marked,positivePart,he]
  simp only [GeneralSite.value,marked,positivePart,flatSite,ite_eq_right he]
  exact split_input (s.finite_disk c z) Y (Nat.pos_of_ne_zero he)

theorem flat_admissible (s : GeneralSite) (c : Candidate) (z : ℝ) (hy : 0 < Y) :
    (s.flatSite c z Y).admissible Y 1 := by
  rw [GeneralSite.admissible,rpow_one,exp_log hy]
  exact ⟨le_rfl,le_rfl⟩

theorem flat_distance (s : GeneralSite) (c : Candidate) (hq : (c.q:ℝ) ≤ z) (Y : ℝ) :
    distSq (s.flatSite c z Y).f (twist c.flat.χ c.flat.t) Y ≤ lowLoss ⌊z⌋₊ := by
  let f := s.finitePart c z
  let g := twist c.χ 0
  have hu (p) (hp : p ∈ primes Y) : 1 - (f p * conj (g p)).re ≤ 2 := by
    have h := (mem_filter.mp hp).2.pos
    have hh := disk_inner ((s.finite_disk c z).2.1 p h) ((twist_disk c.χ 0).2.1 p h)
    linarith [(abs_le.mp hh).1]
  have hv (p) (hp : p ∈ primes Y) (hw : ⌊z⌋₊ < p) : 1 - (f p * conj (g p)).re ≤ 0 := by
    have h := (mem_filter.mp hp).2
    have hz : z < (p:ℝ) := lt_of_not_ge fun e => hw.not_ge (Nat.le_floor e)
    have hc := h.coprime_iff_not_dvd.mpr (show ¬p ∣ c.q from fun he =>
      (Nat.cast_le.mpr (Nat.le_of_dvd c.pos he) : (p:ℝ) ≤ c.q).not_gt (hq.trans_lt hz))
    have hf : f p = c.χ p := by simpa [f] using (s.finite_match c hq).2 p h hz 1
    have hg : g p = c.χ p := by simp [g,twist]
    rw [hf,hg,Complex.mul_conj',char_unit c.χ hc]
    norm_num
  have he := omit_low (W:=⌊z⌋₊) (y:=Y) (u:=fun p => 1-(f p * conj (g p)).re)
    (v:=fun _ => 0) hu (fun _ _ => le_rfl) hv
  rw [show (∑ p ∈ primes Y, (0:ℝ)/p) = 0 by simp,zero_add] at he
  exact he

theorem flat_matches (s : GeneralSite) (c : Candidate) (hq : (c.q:ℝ) ≤ z) :
    ∀ᶠ Y : ℝ in atTop, c.flat.matchesSite (s.flatSite c z Y) Y 1 (fitCost 1 / 4) := by
  have hp : 0 < fitCost 1/4 := by norm_num [fitCost]
  filter_upwards [eventually_ge_atTop 0,tendsto_log_atTop.eventually_ge_atTop (c.q:ℝ),
    loglog_grows.eventually_ge_atTop (lowLoss ⌊z⌋₊ / (fitCost 1/4))] with Y hy hl ht
  refine ⟨⟨by rw [rpow_one];exact hl,by simpa [Candidate.flat]⟩,(flat_distance s c hq Y).trans ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp ht

theorem flat_ratio (s : GeneralSite) (c : Candidate) (z Y : ℝ) {n : ℕ} (hn : 0 < n) :
    ratio (s.flatSite c z Y).f c.flat.H n = lowPart z (ratio s.f c.H) n := by
  rw [ratio,Candidate.flat_H,GeneralSite.flatSite]
  simp only [GeneralSite.finitePart,mul_right_comm (extendedChar c.χ n) _ (conj _),
    (extendedChar_phase c.χ).cancel hn,one_mul]

theorem flat_kernel (s : GeneralSite) (c : Candidate) (z Y x : ℝ) :
    siteKernel (s.flatSite c z Y) c.flat x = positivePart (s.finitePart c (min z x)) := by
  funext n
  by_cases he : n = 0
  · simp [siteKernel,positivePart,he]
  have hn := Nat.pos_of_ne_zero he
  rw [siteKernel,positivePart,positivePart,ite_eq_right he,ite_eq_right he,
    GeneralSite.model,lowPart,flat_ratio s c _ _ (parts_pos x hn).1,c.flat_H,
    GeneralSite.finitePart,lowPart,lowPart,smooth_smooth _ _ hn]

theorem flat_scalar (s : GeneralSite) (c : Candidate) (Y : ℝ) (hw : (W:ℝ) ≤ z) (hz : z ≤ x) :
    siteScalar (s.flatSite c z Y) c.flat W x = siteScalar s c W z := by
  have hs : primeBand W z ⊆ primeBand W x := by
    intro p hp
    obtain ⟨h,h',h''⟩ := (mem_primeBand hw).mp hp
    exact (mem_primeBand (hw.trans hz)).mpr ⟨h,h',h''.trans hz⟩
  unfold siteScalar bandScalar
  rw [← prod_subset hs (f:=fun p => expectedDigit p
    (ratio (s.flatSite c z Y).f c.flat.H p))]
  · refine prod_congr rfl fun p hp => ?_
    obtain ⟨h,_,h'⟩ := (mem_primeBand hw).mp hp
    rw [flat_ratio s c _ _ h.pos,lowPart,smooth_prime _ h,ite_eq_left h']
  intro p hp he
  obtain ⟨h,h',_⟩ := (mem_primeBand (hw.trans hz)).mp hp
  have hu : ¬(p:ℝ) ≤ z := fun hv => he ((mem_primeBand hw).mpr ⟨h,h',hv⟩)
  rw [flat_ratio s c _ _ h.pos,lowPart,smooth_prime _ h,ite_eq_right hu,(s.mult.ratio c.phase).1]
  simp [expectedDigit]

variable {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    {w : ℕ → ℂ} {s : Fin k → GeneralSite} {c : Fin k → Candidate}

def auxSites (s : Fin k → GeneralSite) (c : Fin k → Candidate) (z Y : ℝ) :=
  fun j => (s j).flatSite (c j) z Y

def flats (c : Fin k → Candidate) := fun j => (c j).flat

def bandProduct (s : Fin k → GeneralSite) (c : Fin k → Candidate) (W : ℕ) (z : ℝ) :=
  ∏ j, siteScalar (s j) (c j) W z

theorem bandProduct_bound (s : Fin k → GeneralSite) (c : Fin k → Candidate) (W : ℕ) (z : ℝ) :
    ‖bandProduct s c W z‖ ≤ 1 :=
  prod_unit_bound fun _ _ => siteScalar_bound _ _ _ _

theorem aux_marked (Y z : ℝ) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (s : Fin k → GeneralSite) (c : Fin k → Candidate) (w : ℕ → ℂ) :
    markedRow a b (auxSites s c z Y) w = arithmeticRow a b z s c w := by
  simp only [markedRow,auxSites,GeneralSite.flat_value,arithmeticRow]

theorem aux_fit (hq : ∀ j, ((c j).q:ℝ) ≤ z) (s : Fin k → GeneralSite) :
    ∀ᶠ N : ℕ in atTop, z ≤ splitScale N 1 ∧
      (∀ j, (auxSites s c z N j).admissible N 1) ∧
      (∀ j, (flats c j).matchesSite (auxSites s c z N j) N 1 (fitCost 1/4)) := by
  have he : ∀ᶠ Y : ℝ in atTop, ∀ j, (flats c j).matchesSite (auxSites s c z Y j) Y 1
      (fitCost 1/4) := eventually_all.mpr fun j => flat_matches _ _ (hq j)
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually he,h.eventually_gt_atTop 0,
    ((split_grows one_pos).comp h).eventually_ge_atTop z] with N hn hp hz
  exact ⟨hz,fun _ => flat_admissible _ _ _ hp,hn⟩

theorem aux_reduced (hw : (W:ℝ) ≤ z) (hz : z ≤ x)
    (a : Fin k → ℕ) (b : Fin k → ℤ) (s : Fin k → GeneralSite)
    (c : Fin k → Candidate) (w : ℕ → ℂ) (Y : ℝ) (n : ℕ) :
    siteRow a b (fun j => reducedKernel (auxSites s c z Y j) (flats c j) W x) w n =
      bandProduct s c W z * arithmeticRow a b W s c w n := by
  simp only [auxSites,flats,reducedKernel,flat_scalar _ _ _ hw hz,flat_kernel,
    min_eq_right hw,siteRow,arithmeticRow,bandProduct,prod_mul_distrib]
  ring

end
end AffineElliott
end
