module

public import AffineElliott.PlainGraph
public import AffineElliott.GlobalMarkMoment
public import Chowla.MarkedGraph.Scene

/-! # A fixed power threshold for arbitrary local tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Terminal Chowla.MarkedArithmetic Chowla.MarkedGraph
open Chowla.Ladder (R R_tendsto)
open Chowla.Levels (Word)
variable {D : Scene} {a b B C T α : ℝ} {j : ℕ}

theorem many_graph {M : ℕ → Word → Prop} (act : @Acts D.sig D.U)
    (a : Scale D.X D.h D.Q) (g : Primes D.S D.U D.Q)
    (bd : BandBounds D.S D.P D.P ((R D.x)^5))
    (ht : 200 ≤ T) (hr : markRoot ((R D.x)^5) D.j ≤ T) (hn : T^16 ≤ D.U.card)
    (hm : D.Many (T^3) M) : D.Graphical (T^3) (1/T^16) M := by
  let _ : Signal := D.sig
  have ht' : 0 < T := by linarith
  have hr' : 0 < markRoot ((R D.x)^5) D.j := by
    have h := zero_lt_one.trans_le bd.hpos
    unfold markRoot
    positivity
  have he : (2/T^8)^2 = 4/T^16 := by rw [div_pow,←pow_mul]; norm_num
  have hc : 4 ≤ (2/T^8)^2 * D.U.card := by
    rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    gcongr
  have ht₃ : 0 < T^3 := by positivity
  refine hm.graphical ?_
  intro V f hv hy hlarge _
  have hy' : 1/T^3 * D.Y ≤ (Fintype.card V:ℝ) := by
    rw [Fintype.card_coe,div_mul_eq_mul_div,one_mul,div_le_iff₀ ht₃,mul_comm]
    exact hy
  have hx (i : V) : 1/T^3 * D.h ≤ D.sizeAt i.val (f i) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ ht₃,mul_comm]
    exact (hlarge i).corr
  have hle : 2/T^8 * markRoot ((R D.x)^5) D.j ≤ 1/T^3 * (1/T^3) / 100 := by
    field_simp
    nlinarith
  obtain ⟨E,hg⟩ := plain_graph act a hv g
    (fun i => (hlarge i).support) (fun i => (hlarge i).bounded)
    (by positivity : 0 < 2/T^8) hr' (mark_root bd _ _)
    ((mul_le_mul_of_nonneg_right hle (by positivity)).trans
      (score_lower a (by positivity) (by positivity) hy' hx)) hc
  refine ⟨E,graph_mono hg ?_⟩
  rw [he]
  exact le_of_eq (by ring)

end LastBlock

end
end AffineElliott
end
