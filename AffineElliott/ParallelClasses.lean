module

public import AffineElliott.ClassSwitch

/-! # Form systems grouped by direction, with a free site in each group -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
/-- The number of sites is k+1. Site 0 is the designated free site. -/
structure Parallel where
  k : ℕ
  a : Fin (k+1) → ℕ
  b : Fin (k+1) → ℤ
  forms : Forms a b

abbrev SiteData {G : Type} (L : G → Parallel) :=
  (j : G) → Fin ((L j).k+1) → GeneralSite
abbrev FitData {G : Type} (L : G → Parallel) :=
  (j : G) → Fin ((L j).k+1) → Candidate

variable {ι G : Type} [Fintype ι] [Fintype G] {K : Set (ι → ℝ)} {u : G → ι → ℤ}
    {L : G → Parallel} {M d : ℕ} {α B δ x : ℝ} {X : ℕ → ℝ}
    {S : ℕ → SiteData L} {E : ℕ → FitData L} {w : ℕ → (ι → ZMod M) → ℂ}

structure Geometry (K : Set (ι → ℝ)) (u : G → ι → ℤ) : Prop where
  body : Body K
  positive : ∀ j, Positive K (u j)
  independent : Independent u

def Input (L : G → Parallel) := ∀ j, FreeAssumption (L j).k

omit [Fintype G] in
theorem singleton_input (h : ∀ j, (L j).k = 0) : Input L := by
  intro j
  rw [h]
  exact one_free

def Admissible (L : G → Parallel) (S : SiteData L) (x α R : ℝ) :=
  ∀ j, FreeRange (S j) x α R

def Growing (L : G → Parallel) (X : ℕ → ℝ) (S : ℕ → SiteData L) (α : ℝ) :=
  ∀ j, FreeSites X (fun i => S i j) α

def Fitted (L : G → Parallel) (S : SiteData L) (E : FitData L) (x B : ℝ) :=
  ∀ j, SystemFit (beta (L j).a (L j).b) (S j) (E j) x B

def rows (L : G → Parallel) (S : SiteData L) := fun j => raw (L j).a (L j).b (S j)
def models (L : G → Parallel) (x α : ℝ) (S : SiteData L) (E : FitData L) :=
  fun j => model (L j).a (L j).b x α (S j) (E j)

def productRow (L : G → Parallel) (u : G → ι → ℤ) (S : SiteData L) (w : (ι → ZMod M) → ℂ) :=
  row u (rows L S) w
def productModel (L : G → Parallel) (u : G → ι → ℤ) (x α : ℝ) (S : SiteData L) (E : FitData L)
    (w : (ι → ZMod M) → ℂ) := row u (models L x α S E) w

omit [Fintype G] in
theorem Admissible.lower {R : ℝ} {s : SiteData L} (h : Admissible L s x α B)
    (hle : R ≤ B) : Admissible L s x α R := fun j => (h j).lower hle

omit [Fintype G] in
theorem rows_disk (S : ℕ → SiteData L) : OnDisk (fun i => rows L (S i)) :=
  Eventually.of_forall fun _ _ _ => raw_bound _ _ _ _

theorem models_disk (hu : α ≤ 1) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (E : ℕ → FitData L) :
    OnDisk (fun i => models L (X i) α (S i) (E i)) :=
  eventually_all.mpr fun j => model_bound _ _ hu hX (hs j) (fun i => E i j)

omit [Fintype G] in
theorem Fitted.heights {s : SiteData L} {e : FitData L} (h : Fitted L s e x B)
    (hx : 1 ≤ x) (hb : 1 ≤ B) (j : G) (r : Fin ((L j).k+1)) :
    |(e j r).t| ≤ amplification (beta (L j).a (L j).b) * B * x^(L j).k :=
  height_bound (L j).forms.2.2 hx (zero_le_one.trans hb) (h j).1 r

theorem class_replacement (hG : Input L) (h : Geometry K u) (hM : 0 < M)
    (hα : 0 < α) (hu : α ≤ 1) (hB : 1 ≤ B) (hX : Tendsto X atTop atTop)
    (hs : Growing L X S α) (hw : BoundedWeight w)
    (he : ∀ᶠ i in atTop, Fitted L (S i) (E i) (X i) B) (d : ℕ) :
    RegionSmall K X d (fun i n => productRow L u (S i) (w i) n -
      productModel L u (X i) α (S i) (E i) (w i) n) :=
  product_change h.body hX hM hw h.independent h.positive (rows_disk S)
    (models_disk hu hX hs E) (fun j => quiet_difference (hG j) (L j).forms hα hu hB hX (hs j)
      (e:=fun i => E i j) (he.mono fun _ hi => hi j)) d

end Directions

end
end AffineElliott
end
