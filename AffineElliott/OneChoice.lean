module

public import AffineElliott.SlowSelection
public import AffineElliott.SpliceAverage
public import AffineElliott.Deficit
public import AffineElliott.FixedPrimeInverse
public import AffineElliott.Cycle

/-! # Realizations of one site and the fixed-prime identities for its error -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {s : GeneralSite} {c : Candidate} {o : Option Candidate} {X K A B y ε δ : ℝ}
  {q W N T : ℕ}

def GeneralSite.testOne (s : GeneralSite) (X : ℝ) : Option Candidate → ℕ → ℂ
  | none => s.value
  | some c => fun n => (s.value n - s.approx X (slowSplit s.cutoff) c.H n)/2

theorem GeneralSite.testOne_bound (s : GeneralSite) (hx : 0 < X)
    (hz : slowSplit s.cutoff ≤ s.cutoff) (o : Option Candidate) (n : ℕ) (hn : 0 < n) :
    ‖s.testOne X o n‖ ≤ 1 := by
  cases o with
  | none => exact s.bound _
  | some c =>
    exact tested_bound (v:=s.value n) (a:=1) (w:=s.approx X _ c.H n)
      (by rw [GeneralSite.testOne,one_mul]) norm_one.le (s.bound n)
      (s.approx_bound hx hz c.phase hn)

theorem GeneralSite.value_coprime (s : GeneralSite) {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hy : (d:ℝ) ≤ s.cutoff) (hc : d.Coprime n) :
    s.value (d*n) = s.f d * s.value n := by
  have he := smooth_of_le hd hy
  simp only [GeneralSite.value,marked,positivePart,ite_eq_right hn.ne',
    ite_eq_right (Nat.mul_pos hd hn).ne',smooth_mul _ hd hn,rough_mul _ hd hn,
    rough_of_small hd he,one_mul,he,s.mult.2.2 d _ hd (parts_pos _ hn).1
      (hc.of_dvd_right (smooth_dvd hn _)),mul_assoc]

theorem GeneralSite.approx_coprime (s : GeneralSite) (c : Candidate) (X : ℝ) {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hy : (d:ℝ) ≤ y) (hc : d.Coprime n) :
    s.approx X y c.H (d*n) = s.f d * s.approx X y c.H n := by
  have he := smooth_of_le hd hy
  rw [GeneralSite.approx,positivePart,ite_eq_right (Nat.mul_pos hd hn).ne',
    GeneralSite.approx,positivePart,ite_eq_right hn.ne',s.model_exact _ c.phase (Nat.mul_pos hd hn),
    s.model_exact _ c.phase hn,smooth_mul _ hd hn,rough_mul _ hd hn,rough_of_small hd he,one_mul,
    he,s.mult.2.2 d _ hd (parts_pos _ hn).1 (hc.of_dvd_right (smooth_dvd hn _))]
  ring

theorem GeneralSite.testOne_rule (s : GeneralSite) (X : ℝ) (o : Option Candidate)
    (hz : slowSplit s.cutoff ≤ s.cutoff) {p : ℕ} (hp : p.Prime) (hs : (p:ℝ) ≤ slowSplit s.cutoff) :
    PrimeRule (s.testOne X o) p := by
  refine ⟨s.f p,s.mult.2.1 _ hp.pos,fun n hn h => ?_⟩
  have h' := hp.coprime_iff_not_dvd.mpr h
  have he := s.value_coprime hp.pos hn (hs.trans hz) h'
  cases o with
  | none => exact he
  | some c =>
    simp only [GeneralSite.testOne,he,s.approx_coprime c X hp.pos hn hs h']
    ring

theorem GeneralSite.testOne_total (s : GeneralSite) (hx : 0 < X)
    (hz : slowSplit s.cutoff ≤ s.cutoff) (hy : s.cutoff ≤ X)
    (hW : 0 < W) (hw : (W:ℝ) ≤ slowSplit s.cutoff) (N : ℕ) (o : Option Candidate) :
    ∑ n ∈ Ioc 0 N, ‖s.testOne X o n -
      withCap W s.f (fun σ : PrimeSigns X => (s.realize W σ).testOne X o) n‖ ≤ 6*N/(W:ℝ) := by
  have h₁ := s.total_error hW (hw.trans hz) hy N
  cases o with
  | none =>
    refine h₁.trans ?_
    gcongr
    norm_num
  | some c =>
    let z := slowSplit s.cutoff
    let f := fun σ : PrimeSigns X => (s.realize W σ).value
    let g := fun σ : PrimeSigns X => (s.realize W σ).approx X z c.H
    have he (n : ℕ) :
        s.testOne X (some c) n -
          withCap W s.f (fun σ : PrimeSigns X => (s.realize W σ).testOne X (some c)) n =
        ((s.value n - withCap W s.f f n) - (s.approx X z c.H n - withCap W s.f g n))/2 := by
      change (s.value n - s.approx X z c.H n)/2 -
        smallCap W s.f n * finiteAvg (fun σ => (f σ n - g σ n)/2) = _
      rw [finiteAvg_div,finiteAvg_sub,withCap,withCap]
      ring
    simp only [he,norm_div,Complex.norm_ofNat,← sum_div]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    refine (sum_le_sum fun n _ => norm_sub_le _ _).trans ?_
    rw [sum_add_distrib]
    refine (add_le_add h₁ (s.approx_total hW hx hw hz hy c.phase N)).trans ?_
    rw [← add_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) N]) (by positivity)

theorem cap_residue {f : ℕ → ℂ} (hf : MultiplicativeDisk f)
    {F : PrimeSigns X → ℕ → ℂ} (hq : 0 < q)
    (hh : ∀ σ, residueBound (F σ) (q*smallPeriod W) N ε) :
    residueBound (withCap W f F) q N ((q*smallPeriod W:ℕ)*(2*ε)) := by
  intro m hm a ha
  let w := fun n : ℕ => if n%q = a then smallCap W f n else 0
  have hw : ∀ n, ‖w n‖ ≤ 1 := by
    intro n
    unfold w
    split
    · exact (smallCap_weight W hf).2 n
    simp
  have he : (∑ n ∈ Ioc 0 m with n%q = a, withCap W f F n) =
      finiteAvg (fun σ => ∑ n ∈ Ioc 0 m, F σ n * w n) := by
    rw [sum_filter,finiteAvg_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [finiteAvg_mul,withCap,mul_comm (smallCap _ _ _)]
    unfold w
    split <;> simp
  rw [he]
  refine finiteAvg_bound fun σ => residue_weighted (Nat.mul_pos hq (smallPeriod_pos _))
    (hh σ) (Nat.zero_le _) hm hw ?_
  intro i _ j _ hij
  have h₁ : i%q = j%q := hij.of_dvd (dvd_mul_right ..)
  have h₂ := periodic_eq (smallCap_weight W hf).1 (hij.of_dvd (dvd_mul_left ..))
  simp only [w,h₁,h₂]

theorem residue_transfer {f g : ℕ → ℂ} {L : ℝ} (hg : residueBound g q N ε)
    (hd : ∑ n ∈ Ioc 0 N, ‖f n-g n‖ ≤ L) :
    residueBound f q N (L+ε) := by
  intro m hm a ha
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (hg m hm a ha))
  rw [← sum_sub_distrib]
  exact (norm_sum_le ..).trans ((sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans (Ioc_subset_Ioc le_rfl hm)) (fun _ _ _ => norm_nonneg _)).trans hd)

theorem SingleChoice.realize {L D : ℝ} (h : SingleChoice s.f s.cutoff A K o)
    (hw : s.cutoff ≤ X) (hl : L ≤ A) (hd : 2*(2*D+lowLoss W)+2*L ≤ A)
    (he : o = none → deficit s.f s.cutoff ≤ D) (σ : PrimeSigns X) :
    SingleChoice (s.realize W σ).f s.cutoff L (max K (2*K+lowLoss W)) o := by
  cases o with
  | none =>
    intro c hc
    have hf := (signed_close s.mult hw W σ).trans (by linarith [he rfl] :
        2 * deficit s.f s.cutoff + lowLoss W ≤ 2*D+lowLoss W)
    have hh := disk_triangle s.mult (s.realize W σ).phase.1 (twist_disk c.χ c.t) s.cutoff
    refine h c ⟨hc.1.trans hl,hc.2.1.trans hl,hh.trans ?_⟩
    change distSq (s.realize W σ).f s.f s.cutoff ≤ _ at hf
    linarith [hc.2.2]
  | some c =>
    change BoundedFit s.f s.cutoff c K at h
    refine ⟨h.1.trans (le_max_left ..),h.2.1.trans (le_max_left ..),?_⟩
    exact (signed_fit s.mult (twist_disk c.χ c.t).2.1 hw W σ).trans
      ((by linarith [h.2.2] : 2 * distSq s.f (twist c.χ c.t) s.cutoff + lowLoss W ≤
        2*K+lowLoss W).trans (le_max_right ..))

end
end AffineElliott
end
