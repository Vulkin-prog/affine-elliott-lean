module

public import AffineElliott.ClassFactors

/-! # A common split for the arithmetic data and the exact archimedean factor -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open MeasureTheory
variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

def rebased (L : G → Parallel) (x α : ℝ) (s : SiteData L) (e : FitData L) : SiteData L :=
  fun j => commonSites x α (s j) (e j)

def arithmetic (L : G → Parallel) (x α : ℝ) (s : SiteData L) (e : FitData L) :=
  arith L (rebased L x α s e) e (splitScale x 1)

def scalar (L : G → Parallel) (x α : ℝ) (s : SiteData L) (e : FitData L) :=
  ∏ j, (L j).scalar x α (s j) (e j)

def phase (L : G → Parallel) (u : G → ι → ℤ) (x : ℝ) (e : FitData L) (z : ι → ℝ) :=
  ∑ j, logPhase (L j).a (L j).b (fun r => (e j r).t) (x * form (u j) z)

def motion (L : G → Parallel) (u : G → ι → ℤ) (x : ℝ) (e : FitData L) (z : ι → ℝ) :=
  Complex.exp ((phase L u x e z:ℂ) * Complex.I)

def envelope (L : G → Parallel) (u : G → ι → ℤ) (x α : ℝ) (s : SiteData L)
    (e : FitData L) (z : ι → ℝ) :=
  ∏ j, (L j).envelope (u j) x α (s j) (e j) z

theorem envelope_eq (L : G → Parallel) (u : G → ι → ℤ) (x α : ℝ) (s : SiteData L)
    (e : FitData L) (z : ι → ℝ) :
    envelope L u x α s e z = scalar L x α s e * motion L u x e z := by
  simp only [envelope,Parallel.envelope,prod_mul_distrib,scalar,motion,phase,
    Complex.ofReal_sum,sum_mul,Complex.exp_sum,Parallel.rotor,directional,wave]

theorem envelopes (h : Geometry K u) (hu : α ≤ 1) (hB : 0 ≤ B) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B) :
    Waves K (fun i => envelope L u (X i) α (S i) (E i)) :=
  Waves.prod (F:=fun j i => (L j).envelope (u j) (X i) α (S i j) (E i j)) (S:=univ)
    (fun j _ => Parallel.envelope_waves h.body (h.positive j) hB hu hX (hs j)
      (he.mono fun _ hi => hi j))

omit [Fintype G] in
theorem arithmetic_approx (hX : Tendsto X atTop atTop)
    (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B) (α : ℝ) (j : G) :
    Approx X X (fun i => arithmetic L (X i) α (S i) (E i) j) :=
  finite_approx (L j).forms hX hX ((split_grows one_pos).comp hX)
    (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)
    (B:=B) (c:=fun i => E i j) (he.mono fun _ hi r => ((hi j).2 r).1)
    (fun i => rebased L (X i) α (S i) (E i) j)

theorem factors (h : Geometry K u) (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (E : ℕ → FitData L) :
    ∀ᶠ i in atTop, ∀ p : ι → ℤ, scaled (X i) p ∈ K →
      lines u (models L (X i) α (S i) (E i)) p =
      envelope L u (X i) α (S i) (E i) (scaled (X i) p) *
        lines u (arithmetic L (X i) α (S i) (E i)) p := by
  have he := eventually_all.mpr fun j => (L j).factor h.body (h.positive j) hu hX (hs j)
    (fun i => E i j)
  filter_upwards [he] with i hi p hp
  rw [lines,envelope,lines,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => hi j p hp

theorem model_formula [NeZero M] (h : Geometry K u)
    (hu : α ≤ 1) (hB : 0 ≤ B) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (hw : BoundedWeight w)
    (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B) :
    Tendsto (fun i => avg X (fun l => mask K (X l) (w l))
        (fun l => lines u (models L (X l) α (S l) (E l))) i -
      scalar L (X i) α (S i) (E i) * (∫ z in K, motion L u (X i) (E i) z) *
        jointHaar L u (rebased L (X i) α (S i) (E i)) (E i) (splitScale (X i) 1) (w i))
      atTop (𝓝 0) := by
  have ht := parallel_samples h hX hw (envelopes h hu hB hX hs he) ((split_grows one_pos).comp hX)
    (Eventually.of_forall fun _ => le_rfl) (B:=B) (E:=E)
    (he.mono fun _ hi j r => ((hi j).2 r).1) (fun i => rebased L (X i) α (S i) (E i))
  apply ht.congr'
  filter_upwards [factors h hu hX hs E] with i hi
  refine congrArg₂ (· - ·) ?_ ?_
  · apply latticeMean_congr
    intro p
    by_cases hp : scaled (X i) p ∈ K
    · dsimp only
      rw [weigh,hi p hp,mul_assoc]
      rfl
    simp [weigh,mask,hp]
  simp_rw [envelope_eq,integral_const_mul,Function.comp_apply]

end Directions

end
end AffineElliott
end
