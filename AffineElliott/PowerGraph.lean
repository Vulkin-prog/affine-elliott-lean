module

public import AffineElliott.PowerCosts
public import Chowla.MarkedGraph.Scene

/-! # Cofactor extraction with a power lower bound for the density -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.Ladder Chowla.MarkedArithmetic Chowla.MarkedGraph
open Chowla.Levels (Word)
variable {D : Scene} {a b B C η : ℝ} {j i d s n : ℕ} {P U H N L : ℝ}
variable {ι : Type*} {f : ι → Word} {p q T : ℝ}

theorem count_outer (w : D.Window a b B C) (hb : 1000000 ≤ b) :
    exp (R D.x) ≤ D.U.card := by
  have hr := zero_lt_one.trans_le w.scale
  apply le_of_mul_le_mul_right (le_trans _ w.card_bound) (pow_pos hr 5)
  apply (log_le_log_iff (by positivity) w.Q_pos).mp
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hb hr.le,w.lowerQ,log_le_sub_one_of_pos hr,w.scale]

theorem cost_inv {x η : ℝ} : exp (-sensitivity x η/16) = 1/(power x η)^32 := by
  rw [show -sensitivity x η/16 = -((32:ℕ):ℝ)*(η*R x) by
    unfold sensitivity; push_cast; ring,neg_mul,exp_neg,exp_natCast_mul,one_div]
  rfl

theorem graph_room (ht : 100 ≤ T) (hu : T^16 ≤ (D.U.card:ℝ)) :
    128*(5*(1/T^32)) ≤ (1/T^3 * (1/T^3)/100)^2 ∧
    4 ≤ (1/T^3 * (1/T^3)/100)^2 * D.U.card ∧
    1/T^16 ≤ (1/T^3 * (1/T^3)/100)^2/4 := by
  have h₁ : 1 ≤ T := by linarith
  have h₀ : 0 < T := by linarith
  have h₂ : 6400000 ≤ T^4 := le_trans (by norm_num : (6400000:ℝ) ≤ 100^4)
    (pow_le_pow_left₀ (by norm_num) ht 4)
  have h₃ : 6400000 ≤ T^20 := h₂.trans (pow_le_pow_right₀ h₁ (by decide))
  have h₄ : 40000*T^12 ≤ (D.U.card:ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : 40000 ≤ T^4) (pow_nonneg h₀.le 12))
      (by rw [← pow_add];exact hu)
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> linarith

def Compare (D : Scene) (d : ℕ) (p q : ℝ) (f : ι → Word) :=
  ∀ a ∈ D.U, ∀ b ∈ D.U, ∀ (i l : ι) (x : ℕ),
    ResponseOn d (step D.h D.Q) p q x (pair (f i) (f l) a b)

theorem replace_pairs (w : D.Window a b B C) (hb : 1000000 ≤ b)
    (h : SceneBounds D D.j) (hstep : (step D.h D.Q:ℝ) ≤ exp (log D.h))
    (he : Enough d D.j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) p q)
    (hf : Compare D d p q f) :
    Discrepancy D.S D.U D.j (length D.X D.Q) (step D.h D.Q) f (5*exp (-p/16)) := by
  intro a ha b hb' i l
  have hs := slide_mark h.inner _ he (w.step_ge (by linarith)) hstep 0
    (fun x => pair (f (i x)) (f (l x)) a b)
    (fun x _ => hf a ha b hb' (i x) (l x) x)
  rw [zero_add,show Ico 0 (length D.X D.Q) = range (length D.X D.Q) by ext i; simp] at hs
  exact hs.trans_eq (by ring)

theorem power_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j : ℕ) (hη : 0 < η) (hη' : 16*η ≤ 1) (hc : charge s * η ≤ a) :
    ∀ᶠ D in scenes a b B C j, let T := power D.x η; ∀ (V : Finset ℕ) (f : V → Word), Blocks D.X D.h (fun i : V => i.val) →
      D.Y ≤ T^3 * V.card → (∀ i : V, D.Large (T^3) i.val (f i)) →
      Compare D (s+1) (sensitivity D.x η) (expense s (sensitivity D.x η)) f →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1/T^16) := by
  filter_upwards [window,scene_acts,scene_scale,scene_step,scene_bounds ha hb hB hC j,
    large_x.eventually (range_cost hη hc j),
    ((power_large hη).comp large_x).eventually_ge_atTop 100] with D hw act hs he hm ht hr
  let _ : Signal := D.sig
  let T := power D.x η
  change 100 ≤ T at hr
  have hpos : 0 < T := by linarith
  have hcard : T^16 ≤ (D.U.card:ℝ) := by
    apply le_trans _ (count_outer hw.1 hb)
    unfold T power
    rw [← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hη' (zero_le_one.trans hw.1.scale)]
  have hnum := graph_room (D:=D) hr hcard
  have hP : exp (a*R D.x) ≤ D.P := (exp_le_exp.mpr hw.1.lowerP).trans_eq
    (exp_log (by exact_mod_cast (show 0 < D.P by have := hw.1.posP; omega)))
  have hcost := ht hm.cofactor hP
  rw [← hw.2] at hm hcost
  dsimp only
  intro V f hv hy hlarge hp
  have hy' : 1/T^3 * D.Y ≤ (Fintype.card V:ℝ) := by
    rw [Fintype.card_coe,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact hy
  have hcorr (i : V) : 1/T^3 * D.h ≤ D.sizeAt i.val (f i) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact (hlarge i).corr
  have hrep := replace_pairs hw.1 hb hm he hcost hp
  rw [cost_inv] at hrep
  obtain ⟨E,hg⟩ := extract_per_vertex act hs hv (hw.1.graph_primes (by linarith))
    (fun i => (hlarge i).support) (fun i => (hlarge i).bounded)
    (by positivity) (by positivity) hy' hcorr hrep hnum.1 hnum.2.1
  exact ⟨E,graph_mono hg hnum.2.2⟩

def PolynomialClass (d h : ℕ) (T : ℝ) (u : ℕ) (f : Word) :=
  ∃ F, Abelian.Test d h u T F f

theorem polynomial_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j : ℕ) (hη : 0 < η) (hη' : 16*η ≤ 1) (hc : charge s * η ≤ a) :
    ∀ᶠ D in scenes a b B C j, let T := power D.x η;
    D.Many (T^3) (PolynomialClass (s+1) D.h (T^16)) →
      D.Graphical (T^3) (1/T^16) (PolynomialClass (s+1) D.h (T^16)) := by
  filter_upwards [power_graph ha hb hB hC j hη hη' hc,scene_scale,
    (rad_tendsto.const_mul_atTop hη).eventually_ge_atTop 1] with D hg hs hr
  have hm := hs.step_pos
  let _ : NeZero (step D.h D.Q) := ⟨hm.ne'⟩
  change 1 ≤ η*R D.x at hr
  let p := sensitivity D.x η
  have hp : 8 ≤ p := by unfold p sensitivity;linarith
  have he : expense s p = (factor s:ℝ)*p + p := by unfold expense;ring
  have ht : ((power D.x η)^16)^2 ≤ exp p := by
    unfold power p sensitivity
    rw [← pow_mul,← exp_natCast_mul,exp_le_exp]
    push_cast
    linarith
  dsimp only
  intro hm'
  apply hm'.graphical
  intro V f hv hy hl hf
  apply hg V f hv hy hl
  intro a _ b _ i l x
  obtain ⟨F,hF⟩ := hf i
  obtain ⟨G,hG⟩ := hf l
  rw [he]
  exact poly_pair hF hG hp ht

end LastBlock

end
end AffineElliott
end
