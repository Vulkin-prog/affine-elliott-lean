module

public import AffineElliott.FlexibleDescent

/-! # A simultaneous bound over all geometries on one array -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla
open Chowla.Terminal
open Chowla.Ladder (R)
open Chowla.Levels (Word)
open Chowla.Direct (Geometry Grid NativeWord)
open ErdosGRH
variable {a b B C : ℝ} {j s d k m u h : ℕ} {p q : ℝ} {D : Scene}
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {E β : ℝ}

theorem valid_varies (s m h : ℕ) (p : ℝ) : Valid h (Varies s m h p) :=
  fun _ _ hf => properties (.inr hf)

theorem maximal_mono (hx : 0 ≤ D.x) (hp : p ≤ q) (s m : ℕ) :
    maximal D s m p ≤ maximal D s m q :=
  average_mono hx (valid_varies s m D.h q) (fun _ _ h => varies_mono h hp)

set_option linter.concreteInstances false
variable [Pace] {F : Filter Scene}

theorem boost_mass (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j k : ℕ) :
    ∀ᶠ D in scenes a b B C j, D.MassError (1/(boost D.x k)^2) := by
  let η := a / charge 0
  have hc := charge_pos 0
  have hη : 0 < η := by unfold η; positivity
  have he : charge 0 * η ≤ a := by unfold η; field_simp; exact le_rfl
  filter_upwards [power_mass ha hb hB hC j hη he,
    large_x.eventually (boost_lt_exp k hη)] with D h ht
  apply le_trans h
  have hp := boost_pos D.x k
  have h₁ : boost D.x k ≤ power D.x η := ht.le
  gcongr

theorem flexible_mean (hGRH : DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (hβ : 0 < β) (hr : RowSharp F β) (hf : F ≤ scenes a b B C j) (s m : ℕ) :
    ∀ᶠ D in F, maximal D s m (tempo D.x) ≤ 1/exp (tempo D.x) := by
  have hd := flexible_descent hGRH ha hb hB hC hβ hr hf
  have hx := large_x.mono_left hf
  filter_upwards [window.filter_mono hf,exclude_adapted hf hd s m (by decide : 1 ≤ 2),
    (boost_mass ha hb hB hC j 1).filter_mono hf,
    (tempo_tendsto.mono_left hf).eventually_ge_atTop 4,
    ((boost_atTop 1 (by decide)).comp hx).eventually_ge_atTop 4] with D hw he hm hu ht
  have hq : tempo D.x ≤ log (boost D.x 2) := by
    rw [boost,Real.log_exp]
    nlinarith
  have ht' : boost D.x 1 ^ 3 ≤ 4*(boost D.x 2)^2 := by
    have hl : boost D.x 1 ^ 3 ≤ boost D.x 2 :=
      boost_nat_pow (by norm_num; linarith) (by linarith) 1
    have hp := boost_ge_one hw.1.scale 2
    nlinarith
  have hh : ¬ D.Many ((boost D.x 1)^3) (Varies s m D.h (tempo D.x)) := by
    intro h
    exact he ((h.mono ht').map (fun _ _ _ h => varies_mono h hq))
  have hc := peak_bound hw.1 (valid_varies s m D.h (tempo D.x)) ht hm hh
  rw [show exp (tempo D.x) = boost D.x 1 by rw [boost,pow_one]]
  exact hc

/-- The general terminal estimate, prior to extracting a fixed exponent. -/
theorem terminal_flexible (hGRH : DirichletLNonvanishingRightOfHalf)
    (hs : ArrayControl X σ) (hn : Near X Z E)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s m : ℕ) :
    ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
      maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (tempo (Z i)) ≤ 1/exp (tempo (Z i)) := by
  obtain ⟨β,hβ,hr⟩ := rows_sharp hGRH hs hn ha hb hB hC j
  exact rows_iff.mp (flexible_mean hGRH (half_pos ha) hb (by linarith : b ≤ 2*B) hC
    hβ hr (rows_le hs hn ha hb hB C j) s m)

end LastBlock

end
end AffineElliott
end
