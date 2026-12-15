/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.MarkedGraph.Density
public import Chowla.MarkedArithmetic.SceneRange
public import Chowla.MarkedArithmetic.Powers
public import Chowla.MarkedArithmetic.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Scene-level graph extraction -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal
open Levels Ladder Law MarkedGraph Real


variable {a b B C : ℝ} {j : ℕ} {D : Scene}


open MarkedArithmetic

/-- Only the primes in the outer band must act on the signal for
extraction of the graph. The factors can be removed once the pair
sums are inside absolute values. -/
theorem scene_acts : ∀ᶠ D in scenes a b B C j, @Acts D.sig D.U := by
  let A := ⌈B+1⌉₊
  filter_upwards [window,large_spot.eventually (tests_eventually A)] with D hw ht
  let _ : Signal := D.sig
  intro p hp
  obtain ⟨⟨_,hu⟩,hp'⟩ := mem_primes.mp hp
  apply ht.acts p hp'
  have hq : 0 < (D.Q:ℝ) := by exact_mod_cast (show 0 < D.Q by have := hw.1.posQ; omega)
  have hp₀ := hp'.pos
  have hl := log_le_log (by positivity : 0 < (p:ℝ)) (show (p:ℝ) ≤ 2*D.Q by exact_mod_cast hu.le)
  rw [log_mul (by norm_num) hq.ne'] at hl
  have hA : B+1 ≤ (A:ℝ) := Nat.le_ceil _
  linarith [hw.1.upperQ,hw.1.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    mul_le_mul_of_nonneg_right hA (by linarith [hw.1.scale] : 0 ≤ R D.x)]

/-- Apply arithmetic replacement and cofactor extraction to exactly the
blocks supplied by the caller. No thinning of the vertices is needed. -/
theorem graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d c k l : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hl : k+3 ≤ l) :
    ∀ᶠ D in scenes a b B C j, ∀ (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ rate D.x k * V.card →
      (∀ i : V, D.Large (rate D.x k) i.val (f i)) →
      PairTests D.U d c (step D.h D.Q) ((log (R D.x))^l) ((log (R D.x))^l) f →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / rate D.x (k+2)) := by
  obtain ⟨A,hA,huniform⟩ := uniform_nu d hd c
  have ht := tests_pow (2^(d+1)) A l (Nat.one_le_two_pow) hA (by omega)
  have hb' : 2 ≤ b := by linarith only [hb]
  filter_upwards [window, scene_acts, scene_scale, scene_step, scene_nu ha hb hB hC j,
    log_rad_tendsto.eventually ht,
    scene_thresholds (show 0<b by linarith only [hb]) k l hk hl] with D hw act hs he hm ht hnum
  let _ : Signal := D.sig
  intro V f hv hy hlarge hp
  have hr := rate_pos D.x k
  have hy' : 1 / rate D.x k * D.Y ≤ (Fintype.card V:ℝ) := by
    rw [Fintype.card_coe,div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact hy
  have hc (i : V) : 1 / rate D.x k * D.h ≤ D.sizeAt i.val (f i) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr,mul_comm]
    exact (hlarge i).corr
  have ht' := huniform hm.1 j hm.2.2 ht hm.2.1 (hw.1.step_ge hb') he 0
  rw [← hw.2] at ht'
  obtain ⟨E,hg⟩ := hp.extract act hs hv (hw.1.graph_primes hb')
    (fun i => (hlarge i).support) (fun i => (hlarge i).bounded)
    (by positivity) (by positivity) hy' hc ht' hnum.1 hnum.2.1
  exact ⟨E,graph_mono hg hnum.2.2⟩

/-- Simultaneous witnesses for graph and arithmetic largeness. -/
def Scene.Graphical (D : Scene) (T δ : ℝ) (M : ℕ → Word → Prop) : Prop :=
  ∃ (V : Finset ℕ) (f : V → Word) (E : Lift.Edges V),
    (∀ i : V, M i.val (f i) ∧ D.Large T i.val (f i)) ∧
    Blocks D.X D.h (fun i : V => i.val) ∧ D.Y ≤ T * V.card ∧
    Graph E (fun i : V => i.val) f D.U D.X D.h D.Q δ

theorem Scene.Many.graphical {M : ℕ → Word → Prop} {T δ : ℝ}
    (h : D.Many T M)
    (hg : ∀ (V : Finset ℕ) (f : V → Word), Blocks D.X D.h (fun i : V => i.val) →
      D.Y ≤ T * V.card → (∀ i : V, D.Large T i.val (f i)) →
      (∀ i : V, M i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q δ) :
    D.Graphical T δ M := by
  obtain ⟨V,hv,hy,hw⟩ := h.data
  choose f hf using fun i : V => hw i.val i.property
  obtain ⟨E,he⟩ := hg V f hv hy (fun i => (hf i).2) (fun i => (hf i).1)
  exact ⟨V,f,E,hf,hv,hy,he⟩

end Chowla.Terminal
