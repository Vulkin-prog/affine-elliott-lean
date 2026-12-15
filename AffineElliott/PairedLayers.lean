module

public import AffineElliott.Model
public import Chowla.Subdirect.Lower
public import OAI.Combinatorics.Progressions.Estimates.LieFiniteProduct

/-! # Paired dilations through the lower central series -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla Chowla.Subdirect LieModule
namespace FH
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {K : LieSubalgebra ℚ (Bool → L)} {p q j k n s : ℕ}

/-- The two horizontal projections of a degree-j coefficient scale
by powers of q and p, respectively. -/
def coeff (p q j : ℕ) (i : Bool) : ℚ := ((if i then p else q : ℕ):ℚ)^j

def twin (p q j : ℕ) : L →ₗ[ℚ] (Bool → L) :=
  LinearMap.pi fun i => coeff p q j i • LinearMap.id

theorem twin_apply (p q j : ℕ) (x : L) (i : Bool) :
    twin p q j x i = coeff p q j i • x := rfl

theorem twin_bracket (p q j k : ℕ) (x y : L) (i : Bool) :
    twin p q (j+k) ⁅x,y⁆ i = ⁅twin p q j x i,twin p q k y i⁆ := by
  simp only [twin_apply,coeff,smul_lie,lie_smul,pow_add,mul_smul]
  exact smul_comm _ _ _

/-- The extra error from a commutator in the first input lies two
levels deeper than the second input. -/
theorem comm_error {x y : L} (hx : x ∈ comm L) (hy : y ∈ layer L n) :
    ⁅x,y⁆ ∈ layer L (n+2) := by
  let U : Submodule ℚ L :=
    { carrier := {v | ⁅v,y⁆ ∈ layer L (n+2)}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change ⁅a+b,y⁆ ∈ layer L (n+2)
        rw [add_lie]
        exact Submodule.add_mem (layer L (n+2)).toSubmodule ha hb
      smul_mem' := by
        intro t a ha
        change ⁅t • a,y⁆ ∈ layer L (n+2)
        rw [smul_lie]
        exact Submodule.smul_mem (layer L (n+2)).toSubmodule t ha }
  have hu : comm L ≤ U := by
    refine comm_le fun a b => ?_
    change ⁅⁅a,b⁆,y⁆ ∈ layer L (n+2)
    rw [lie_lie]
    exact Submodule.sub_mem (layer L (n+2)).toSubmodule
      (bracket_mem a (bracket_mem b hy)) (bracket_mem b (bracket_mem a hy))
  exact hu hx

def paired (K : LieSubalgebra ℚ (Bool → L)) (p q n : ℕ) : Set L :=
  {x | x ∈ layer L n ∧ ∃ j : ℕ, 0 < j ∧ ∃ z ∈ K, ∀ i,
    z i - twin p q j x i ∈ layer L (n+1)}

theorem paired_bracket {x y : L} (hx : x ∈ paired K p q 0) (hy : y ∈ paired K p q n) :
    ⁅x,y⁆ ∈ paired K p q (n+1) := by
  obtain ⟨_,j,hj,u,hu,he⟩ := hx
  obtain ⟨hy,k,hk,v,hv,hf⟩ := hy
  refine ⟨bracket_mem x hy,j+k,by omega,⁅u,v⁆,K.lie_mem hu hv,fun i => ?_⟩
  have h₁ := bracket_mem (u i) (hf i)
  have h₂ := comm_error (n:=n) (x:=u i - twin p q j x i) (y:=twin p q k y i)
    (he i) (Submodule.smul_mem (layer L n).toSubmodule _ hy)
  change ⁅u i,v i⁆ - twin p q (j+k) ⁅x,y⁆ i ∈ layer L (n+2)
  rw [twin_bracket,show ⁅u i,v i⁆ - ⁅twin p q j x i,twin p q k y i⁆ =
    ⁅u i,v i - twin p q k y i⁆ + ⁅u i - twin p q j x i,twin p q k y i⁆ by
      rw [lie_sub,sub_lie];abel]
  exact Submodule.add_mem (layer L (n+2)).toSubmodule h₁ h₂

theorem paired_span (h : Submodule.span ℚ (paired K p q 0) = ⊤) (n : ℕ) :
    (layer L n).toSubmodule ≤ Submodule.span ℚ (paired K p q n) := by
  induction n with
  | zero => rw [h];exact le_top
  | succ n ih =>
    apply layer_le
    intro x y hy
    have hx : x ∈ Submodule.span ℚ (paired K p q 0) := by rw [h];trivial
    refine Submodule.span_induction₂
      (p:=fun a b _ _ => ⁅a,b⁆ ∈ Submodule.span ℚ (paired K p q (n+1)))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx (ih hy)
    · exact fun _ _ ha hb => Submodule.subset_span (paired_bracket ha hb)
    · intros;simp
    · intros;simp
    · intro _ _ _ _ _ _ h₁ h₂
      rw [add_lie]
      exact Submodule.add_mem _ h₁ h₂
    · intro _ _ _ _ _ _ h₁ h₂
      rw [lie_add]
      exact Submodule.add_mem _ h₁ h₂
    · intro t _ _ _ _ ht
      rw [smul_lie]
      exact Submodule.smul_mem _ t ht
    · intro t _ _ _ _ ht
      rw [lie_smul]
      exact Submodule.smul_mem _ t ht

theorem last_pair (hnil : layer L s = ⊥) {x : L} (hx : x ≠ 0)
    (h : Submodule.span ℚ (paired K p q 0) = ⊤) :
    ∃ y : L, y ≠ 0 ∧ y ∈ LieAlgebra.center ℚ L ∧ ∃ j : ℕ, 0 < j ∧ twin p q j y ∈ K := by
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, layer L n ≠ ⊥ ∧ layer L (n+1) = ⊥ := by
    have he : ∃ i, layer L i = ⊥ := ⟨s,hnil⟩
    have hp : 0 < Nat.find he := by
      by_contra! he'
      have hbot := Nat.find_spec he
      rw [Nat.eq_zero_of_le_zero he'] at hbot
      have h' : x ∈ layer L 0 := LieSubmodule.mem_top _
      rw [hbot] at h'
      exact hx ((LieSubmodule.mem_bot _).mp h')
    exact ⟨Nat.find he - 1,Nat.find_min he (by omega),by
      rw [Nat.sub_add_cancel hp]; exact Nat.find_spec he⟩
  obtain ⟨y,hy,hne⟩ : ∃ y ∈ paired K p q n, y ≠ 0 := by
    by_contra! hc
    have h0 : Submodule.span ℚ (paired K p q n) ≤ ⊥ :=
      Submodule.span_le.mpr (fun z hz => by simp [hc z hz])
    exact hn (bot_unique fun z hz => (LieSubmodule.mem_bot z).mpr
      (by simpa using h0 (paired_span h n hz)))
  obtain ⟨hy,j,hj,z,hz,he⟩ := hy
  have hcen : y ∈ LieAlgebra.center ℚ L := by
    intro w
    have h' := bracket_mem w hy
    rw [hn'] at h'
    exact (LieSubmodule.mem_bot _).mp h'
  have h' : z = twin p q j y := by
    funext i
    have ht := he i
    rw [hn'] at ht
    exact sub_eq_zero.mp ((LieSubmodule.mem_bot _).mp ht)
  exact ⟨y,hne,hcen,j,hj,h' ▸ hz⟩

end FH

end
end AffineElliott
end
