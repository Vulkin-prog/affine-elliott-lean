module

public import AffineElliott.RealMoments

/-! # Adding an auxiliary phase at a neighboring site -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla (Signal)
variable {d C M : ℕ} {h : Fin d → ℤ} {X : ℕ → ℝ} {l r : ℕ → ℕ}
    {w f ω z q : ℕ → ℕ → ℂ} {F ψ : ℕ → Fin d → ℕ → ℂ} {s : ℕ → Signal}

theorem FixedDilations.conjugate (h : FixedDilations f ω) :
    FixedDilations (fun i n => conj (f i n)) (fun i n => conj (ω i n)) := by
  intro a ha
  filter_upwards [h a ha] with i hi
  exact ⟨(Complex.norm_conj _).trans hi.1,fun n hn => by rw [hi.2 n hn,map_mul]⟩

theorem add_site {N l r : ℕ} (hN : 0 < N) (hr : SampleRange h C N l r) :
    SampleRange (Fin.cons 1 h) (C+1) N l r := by
  intro n hn
  obtain ⟨⟨hp,hb⟩,hj⟩ := hr n hn
  rw [Nat.add_mul,one_mul]
  refine ⟨⟨hp,by omega⟩,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero,translateN]
    omega
  | succ j =>
    rw [Fin.cons_succ]
    exact ⟨(hj j).1,(hj j).2.trans (by omega)⟩

/-- The extra factor has the same analytic status as any other
undistinguished site. It can share a shift with one of them. -/
theorem Carrier.sampling_phase (hz : Carrier X s z) (hs : ArrayLimit X s)
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hq : ∀ i n, ‖q i n‖ ≤ 1) (he : FixedDilations q ω)
    (hM : 0 < M) (hw : ∀ k, Weight M (w k)) (hF : ∀ k j n, ‖F k j n‖ ≤ 1)
    (he' : ∀ j, FixedDilations (fun k => F k j) (fun k => ψ k j))
    (hn : ∀ j, h j ≠ 0) (hh : ∀ j, (h j).natAbs ≤ C)
    (hr : ∀ᶠ k in atTop, SampleRange h C ⌊X k⌋₊ (l k) (r k)) :
    negligible X (fun k => ∑ n ∈ Ioc (l k) (r k),
      q k (n+1) * shiftEntry h (projected s z k) (F k) (w k) n) := by
  let H : Fin (d+1) → ℤ := Fin.cons 1 h
  let G : ℕ → Fin (d+1) → ℕ → ℂ := fun i => Fin.cons (q i) (F i)
  let φ : ℕ → Fin (d+1) → ℕ → ℂ := fun i => Fin.cons (ω i) (ψ i)
  have hg (i j n) : ‖G i j n‖ ≤ 1 := by
    cases j using Fin.cases with
    | zero => simpa [G] using hq i n
    | succ j => simpa [G] using hF i j n
  have hg' (j) : FixedDilations (fun i => G i j) (fun i => φ i j) := by
    cases j using Fin.cases with
    | zero => simpa only [G,φ,Fin.cons_zero] using he
    | succ j => simpa only [G,φ,Fin.cons_succ] using he' j
  have hH (j) : H j ≠ 0 := by
    cases j using Fin.cases with
    | zero => simp [H]
    | succ j => simpa [H] using hn j
  have hC (j) : (H j).natAbs ≤ C+1 := by
    cases j using Fin.cases with
    | zero => simp [H]
    | succ j => simpa [H] using (hh j).trans (Nat.le_succ C)
  have hR : ∀ᶠ k in atTop, SampleRange H (C+1) ⌊X k⌋₊ (l k) (r k) := by
    filter_upwards [hr,hs.large.eventually_ge_atTop 1] with k hk hX
    exact add_site (Nat.floor_pos.mpr hX) hk
  have hmain := shifted_sampling hs.large hz.projected_bound (hz.projected_moments hs hGRH)
    hM hw (hz.projected_fixed hs) hg hg' hH hC hR
  have heq (k n : ℕ) : q k (n+1) * shiftEntry h (projected s z k) (F k) (w k) n =
      shiftEntry H (projected s z k) (G k) (w k) n := by
    unfold shiftEntry
    rw [Fin.prod_univ_succ (n := d)]
    have h₁ : translateN 1 n = n+1 := by unfold translateN; omega
    simp only [H,G,Fin.cons_zero,Fin.cons_succ,h₁]
    ring
  simp_rw [heq]
  exact hmain

end
end AffineElliott
end
