module

public import AffineElliott.Cycle
public import AffineElliott.Joint

/-! # Periodic test functions on integral affine forms -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {a R S : ℕ} {b : ℤ} {f g : ℕ → ℂ}

/-- A positive shift of the intercept by a multiple of the period would
give the same values. This representative also handles negative offsets. -/
def residueArg (R a : ℕ) (b : ℤ) (n : ℕ) := a*n + (b%R).toNat

def onForm (R a : ℕ) (b : ℤ) (f : ℕ → ℂ) (n : ℕ) := f (residueArg R a b n)

theorem onForm_periodic (hf : Function.Periodic f R) (a : ℕ) (b : ℤ) :
    Function.Periodic (onForm R a b f) R := by
  intro n
  have h := periodic_enlarge hf (dvd_mul_left R a) (a*n+(b%R).toNat)
  unfold onForm residueArg
  rwa [mul_add,add_right_comm]

theorem residue_cast (hR : 0 < R) (a : ℕ) (b : ℤ) (n : ℕ) :
    (residueArg R a b n : ZMod R) = a*(n:ZMod R)+b := by
  have he : (0:ℤ) ≤ b%R := Int.emod_nonneg _ (by omega)
  rw [residueArg,Nat.cast_add,Nat.cast_mul,← Int.cast_natCast (R:=ZMod R) (b%R).toNat,
    Int.toNat_of_nonneg he,ZMod.intCast_mod]

theorem onForm_eq (hR : 0 < R) (hf : Function.Periodic f R) {n : ℕ} (hn : 0 < lin a b n) :
    onForm R a b f n = f (lin a b n) := by
  apply periodic_eq hf
  rw [← ZMod.natCast_eq_natCast_iff,residue_cast hR,← Int.cast_natCast (R:=ZMod R) (lin a b n),
    lin_pos_eq hn]
  simp

theorem onForm_disk (hf : Weight R f) (a : ℕ) (b : ℤ) : Weight R (onForm R a b f) :=
  ⟨onForm_periodic hf.1 _ _,fun _ => hf.2 _⟩

variable {k : ℕ} {u : Fin k → ℕ} {v : Fin k → ℤ} {F G : Fin k → ℕ → ℂ}

/-- The periodic product uses residues even where an integral form is nonpositive. -/
def periodicProduct (R : ℕ) (u : Fin k → ℕ) (v : Fin k → ℤ) (f : ℕ → ℂ)
    (F : Fin k → ℕ → ℂ) (n : ℕ) := f n * ∏ j, onForm R (u j) (v j) (F j) n

theorem product_periodic (hf : Function.Periodic f R) (hF : ∀ j, Function.Periodic (F j) R)
    (u : Fin k → ℕ) (v : Fin k → ℤ) :
    Function.Periodic (periodicProduct R u v f F) R := by
  intro n
  unfold periodicProduct
  rw [hf n]
  exact congrArg (f n * ·) (prod_congr rfl fun j _ => onForm_periodic (hF j) _ _ n)

theorem product_disk (hf : Weight R f) (hF : ∀ j, Weight R (F j))
    (u : Fin k → ℕ) (v : Fin k → ℤ) : Weight R (periodicProduct R u v f F) := by
  refine ⟨product_periodic hf.1 (fun j => (hF j).1) _ _,fun n => ?_⟩
  rw [periodicProduct,norm_mul,norm_prod]
  exact (mul_le_of_le_one_left (by positivity) (hf.2 _)).trans
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (hF j).2 _))

theorem periodicProduct_eq (hR : 0 < R) (hF : ∀ j, Function.Periodic (F j) R) (f : ℕ → ℂ) {n : ℕ}
    (hn : ∀ j, 0 < lin (u j) (v j) n) :
    periodicProduct R u v f F n = f n * ∏ j, F j (lin (u j) (v j) n) :=
  congrArg (f n * ·) (prod_congr rfl fun j _ => onForm_eq hR (hF j) (hn j))

theorem periodicProduct_joint (hR : 0 < R) (hF : ∀ j, Function.Periodic (F j) R) (f : ℕ → ℂ)
    {I : Finset ℕ} (hn : ∀ n ∈ I, ∀ j, 0 < lin (u j) (v j) n) :
    ∑ n ∈ I, periodicProduct R u v f F n = joint u v F f I :=
  sum_congr rfl fun n h => periodicProduct_eq hR hF _ (hn n h)

theorem Weight.enlarge (hf : Weight R f) (h : R ∣ S) : Weight S f :=
  ⟨periodic_enlarge hf.1 h,hf.2⟩

theorem Weight.unit (R : ℕ) : Weight R (fun _ => 1) := ⟨fun _ => rfl,fun _ => norm_one.le⟩

end
end AffineElliott
end
