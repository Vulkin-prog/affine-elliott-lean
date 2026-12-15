/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Ladder.Apply
public import Chowla.Ladder.Limit
public import Chowla.Raising.Late

/-! # Supplying the ladder from approximation and the marked theorem

The fixed terminal depth is selected after the correlation threshold and
before the original length or ambient center. All remaining analytic
bounds are uniform in those last two variables.
-/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {c b a A B : ℝ} {J : ℕ}

theorem early (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) : ∃ M, Early W c M :=
  early_supply hθ hn.nets hc hc' (hn.earlyRaising ha hθ hc hc')

theorem late (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (hp : Powers b a A B) (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hm : ∀ᶠ d in arrays, @AtDepth d.sig W a A B J d.x) :
    ∀ᶠ d in arrays, @Late d.sig W d.x a b c 1 1 J := by
  obtain ⟨M,_,ht⟩ := tail_exists (C := 1) hc hc' hb J 1
  have hraise := hn.lateRaising (b := b) (A := A) (D := B) ha hc hc' hp.pos J
  filter_upwards [base_large.eventually (fixed_eventually hθ hp),
    base_large.eventually (space_eventually J),
    (R_tendsto.comp base_large).eventually_ge_atTop (32*4096),
    (R_tendsto.comp base_large).eventually_ge_atTop (32*(128*B)),
    (height_tendsto.comp base_large).eventually_ge_atTop (2*M), base_large.eventually hraise,
    tests_eventually 1, shift_arrays hm ((J:ℝ)+10)]
    with ⟨sig,X⟩ h₁ e h₂ h₃ h₄ hr htst hdepth
  let _ : Signal := sig
  change Late W X a b c 1 1 J
  change Space X J at e
  change TestsAt 1 X at htst
  change 2*M ≤ height X at h₄
  have hact : ∀ p : ℕ, p.Prime → Real.log p ≤ R X →
      ∀ n, signalAt (p*n) = rot p * signalAt n := by
    simpa using htst.acts
  refine ⟨fun p hp' h => hact p hp' (by linarith [e.fence_le,e.pos]), ?_⟩
  intro H hh hh' Z hz hz'
  have hl : M ≤ H := by omega
  have hH := (ht.usable H hl).pos
  obtain ⟨ht₁,ht₂,ht₃⟩ := ht.logs H hl
  have h₆ := (ht.usable H hl).ready.small
  have d := h₁ _ (base_shrink hc'.le e.toBase hh ht₁ ht₂ ht₃ hH)
    (pow_le_one₀ h₆.pos.le (by linarith [h₆.upper]))
  have hs := d.sound e.gt.le hb rfl
  refine ⟨_,hs,?_,?_,?_⟩
  · intro p hp'
    exact hact p (hs.prime₁ p hp') (by linarith [(d.first_bounds hp').2,e.pos])
  · intro i hi j hj
    exact hr H hh hh' Z hz d i hi j hj
  · intro i hi k hk
    exact d.sliding e h₂ h₃ hj hH hh hz hz' hdepth hi hk

/-- A uniform threshold for all large centres with their current arrays.
Only the dyadic terminal estimate and the two wave approximation inputs
are used. The signal need not be globally multiplicative. -/
theorem local_of_marked (hθ : Theta) (hn : Raise.WaveNets W)
    (ha : Raise.LargeApprox W c) (hm : Marked W)
    (hc : 0 < c) (hc' : c < 1) (hphase : Phased W) (hb : 0 < b) :
    ∃ D : ℕ, ∀ᶠ d in arrays, ∀ x h : ℕ, d.x = (x:ℝ) →
      D ≤ h → h ≤ x → @mean d.sig W x h ≤ b := by
  obtain ⟨a,A,B,J,hp,hJ,hj,h⟩ := hm.choose b
  obtain ⟨N,hN⟩ := early hθ hn ha hc hc'
  obtain ⟨D,hd⟩ := uniform_at (C := 1) (η := 1) hc hc' hphase hN hb
    hp.pos (by norm_num) (by norm_num) hJ
  refine ⟨D,?_⟩
  filter_upwards [late hθ hn ha hc hc' hb hp hj h] with d hlate
  intro x k hx hk hk'
  rw [hx] at hlate
  exact hd x k hk hk' (_s := d.sig) hlate

end Chowla.Ladder
