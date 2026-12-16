module

public import AffineElliott.PowerWindows

/-! # Removing the nilfactor in dimension or step zero -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace LastBlock
open Chowla Chowla.Mellin Chowla.Ladder Chowla.Terminal
open Chowla.MarkedArithmetic Chowla.PrimeTwist Chowla.LogWeight
open ErdosGRH
variable {X Z : ℕ → ℝ} {σ : ℕ → Signal} {c α E : ℝ}
variable {D : Scene} {a b B C G K β : ℝ} {j : ℕ}
open Chowla.Direct (Geometry)
open OAI.Erdos3
open scoped TensorProduct
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff
open Chowla.Levels (Word)
variable {s d m h u : ℕ} {p : ℝ} {f : Word}

theorem constant_orbit {G : Geometry s d} {T : Nil G} (hz : s = 0 ∨ d = 0) (n : ℕ) :
    T.eval (fun _ => n) = T.eval (fun _ => 0) := by
  rcases hz with rfl|rfl
  · rw [RationalFilteredNilmanifold.Niltest.eval_step_zero,
      RationalFilteredNilmanifold.Niltest.eval_step_zero]
  · rw [RationalFilteredNilmanifold.Niltest.eval_dimension_zero,
      RationalFilteredNilmanifold.Niltest.eval_dimension_zero]

theorem periodic_form (hz : s = 0 ∨ m = 0) (hk : 1 ≤ K)
    (hf : admissible s m h (log K) u f) :
    ∃ l r q : ℕ, ∃ ψ : Word, u ≤ l ∧ r ≤ u+h ∧ (0 < q ∧ (q:ℝ) ≤ K) ∧
      Function.Periodic ψ q ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n else 0 := by
  rcases hf with rfl|⟨d,hd,G,T,ht⟩
  · exact ⟨u,u,1,0,le_rfl,by omega,⟨by decide,by simpa⟩,
      fun _ => rfl,fun _ => by simp,fun _ => by simp⟩
  obtain ⟨l,r,q,hl,_,hr,hq,hq',ψ,hψ,hψ',he⟩ := ht.data
  rw [exp_log (by linarith)] at hq'
  let c := T.eval (fun _ => 0)
  have hc : ‖c‖ ≤ 1 := (T.norm_eval_le _).trans (by exact_mod_cast ht.norm)
  refine ⟨l,r,q,fun n => ψ n*c,hl,hr,⟨hq,hq'⟩,fun n => congrArg (·*c) (hψ n),?_,?_⟩
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans hc
  · intro n
    rw [he,constant_orbit (by omega : s = 0 ∨ d = 0)]

/-- A pointwise identity for an arbitrary periodic weight on a subinterval. -/
theorem periodic_score {l r : ℕ} (hl : u ≤ l) (hr : r ≤ u+D.h) {ψ : Word}
    (hf : ∀ n, f n = if n ∈ Ico l r then ψ n else 0) :
    D.sizeAt u f =
      ‖∑ n ∈ Ico l r, @tagged D.sig D.S D.U D.j n * ψ n *
        (n:ℂ)^(((0:ℝ):ℂ)*Complex.I)‖ := by
  unfold Scene.sizeAt MarkedGraph.score
  congr 1
  rw [← sum_subset (Ico_subset_Ico hl hr)
    (f := fun n => @Chowla.Levels.Band.F D.sig D.S (Chowla.Levels.Band.mark D.U) D.j n * f n)
    (fun n _ hn => by rw [hf,ite_eq_right hn,mul_zero])]
  refine sum_congr rfl fun n hn => ?_
  simp only [hf,ite_eq_left hn,tagged,Chowla.Levels.Band.F,
    Complex.ofReal_zero,zero_mul,Complex.cpow_zero,mul_one]
  ring

theorem Sharp.sliding (hsharp : Sharp D G K) (hx : 1 < D.x) (hh : 0 < D.h)
    (hs : (D.h:ℝ) ≤ D.x) {t : ℝ} (ht : |t| ≤ D.x^G)
    (l r q : ℕ → ℕ) (ψ : ℕ → Word)
    (hr : ∀ u ∈ starts D.x, u ≤ l u ∧ r u ≤ u+D.h)
    (hq : ∀ u ∈ starts D.x, 0 < q u ∧ (q u:ℝ) ≤ K)
    (hψ : ∀ u ∈ starts D.x, Function.Periodic (ψ u) (q u))
    (hb : ∀ u ∈ starts D.x, ∀ n, ‖ψ u n‖ ≤ 1) :
    ∑ u ∈ starts D.x, ‖∑ n ∈ Ico (l u) (r u), @tagged D.sig D.S D.U D.j n * ψ u n *
      (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤ D.h*(D.x/K) := by
  refine pack_all hx hh hs fun A p => ?_
  exact hsharp t ht A _ (p.windows fun u hu => hr u (p.location hu)) p.volume q ψ
    (fun u hu => hq u (p.location hu)) (fun u hu => hψ u (p.location hu))
    (fun u hu => hb u (p.location hu))

theorem Sharp.zero (hsharp : Sharp D G K) (hx : 1 < D.x) (hh : 0 < D.h)
    (hs : (D.h:ℝ) ≤ D.x) (hk : 1 ≤ K) (hz : s = 0 ∨ m = 0) :
    maximal D s m (log K) ≤ 1/K := by
  have hx₀ : 0 < D.x := by linarith
  unfold maximal
  apply (div_le_iff₀ (by positivity)).mpr
  apply sum_maximum
  intro f hf
  choose! l r q ψ hf' using fun u (hu : u ∈ starts D.x) => periodic_form hz hk (hf u hu)
  have he := hsharp.sliding hx hh hs (t:=0) (by rw [abs_zero]; positivity) l r q ψ
    (fun u hu => ⟨(hf' u hu).1,(hf' u hu).2.1⟩)
    (fun u hu => (hf' u hu).2.2.1)
    (fun u hu => (hf' u hu).2.2.2.1)
    (fun u hu => (hf' u hu).2.2.2.2.1)
  rw [show 1/K*(D.x*D.h) = D.h*(D.x/K) by ring]
  refine le_trans (le_of_eq (sum_congr rfl fun u hu => ?_)) he
  exact periodic_score (hf' u hu).1 (hf' u hu).2.1 (hf' u hu).2.2.2.2.2

theorem length_small (w : D.Window a b B C) (hs : C * (R D.x)^2 ≤ log D.x) :
    (D.h:ℝ) ≤ D.x :=
  (log_le_log_iff (by exact_mod_cast w.h_pos) (zero_lt_one.trans w.large)).mp
    (w.upper.trans hs)

/-- The power in the printed lemma, including the supremum and exact
normalization, whenever the degree or dimension bound is zero. -/
theorem terminal_zero (hGRH : DirichletLNonvanishingRightOfHalf) (hs : ArrayControl X σ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Z : ℕ → ℝ} {E a b B C : ℝ}, Near X Z E →
      0 < a → 1000000 ≤ b → b ≤ B → 0 < C → ∀ j : ℕ,
        ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
          ∀ s m : ℕ, s = 0 ∨ m = 0 →
            maximal ⟨σ i,Z i,P,Q,h,S,j⟩ s m (log ((P:ℝ)^η)) ≤ 1/(P:ℝ)^η := by
  obtain ⟨η,hη,h⟩ := archimedean_power hGRH hs
  refine ⟨η,hη,?_⟩
  intro Z E a b B C hn ha hb hB hC j
  filter_upwards [h hn ha hb hB hC (le_refl 0) j,to_window hs.1 hn ha hb hB C,
    (hn.large hs.1).eventually (length_room C)] with i hi hw hl
  intro P Q H S w s m hz
  let D : Scene := ⟨σ i,Z i,P,Q,H,S,j⟩
  have hD : D.Window (a/2) b (2*B) C := hw P Q H S w
  have hp : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P by have := hD.posP; change 2 ≤ P at this; omega)
  exact (hi P Q H S w).zero hD.large hD.h_pos (length_small hD hl)
    (one_le_rpow hp hη.le) hz

def TwistedBound (D : Scene) (H K : ℝ) :=
  ∀ t : ℝ, |t| ≤ H → ∀ (l r q : ℕ → ℕ) (ψ : ℕ → Word),
    (∀ u ∈ starts D.x, u ≤ l u ∧ r u ≤ u+D.h) →
    (∀ u ∈ starts D.x, 0 < q u ∧ (q u:ℝ) ≤ K) →
    (∀ u ∈ starts D.x, Function.Periodic (ψ u) (q u)) →
    (∀ u ∈ starts D.x, ∀ n, ‖ψ u n‖ ≤ 1) →
    ∑ u ∈ starts D.x, ‖∑ n ∈ Ico (l u) (r u), @tagged D.sig D.S D.U D.j n * ψ u n *
      (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤ D.h*(D.x/K)

/-- Periods up to T^F and saving T^(-F), at any polynomial height in
the original scale. All the intervals and multipliers may vary. -/
theorem twisted_power (hGRH : DirichletLNonvanishingRightOfHalf) (hs : ArrayControl X σ)
    {F : ℝ} (hF : 0 < F) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Z : ℕ → ℝ} {E a b B C G : ℝ}, Near X Z E →
      0 < a → 1000000 ≤ b → b ≤ B → 0 < C → 0 ≤ G → ∀ j : ℕ,
        ∀ᶠ i in atTop, ∀ P Q h S, Parameters (X i) (Z i) P Q h S a b B C →
          TwistedBound ⟨σ i,Z i,P,Q,h,S,j⟩ ((X i)^G) (((P:ℝ)^η)^F) := by
  obtain ⟨β,hβ,h⟩ := archimedean_power hGRH hs
  refine ⟨β/F,by positivity,?_⟩
  intro Z E a b B C G hn ha hb hB hC hG j
  filter_upwards [h hn ha hb hB hC (by positivity : 0 ≤ 2*G) j,
    to_window hs.1 hn ha hb hB C,(hn.large hs.1).eventually (length_room C),
    hn.logs hs.1,hs.1.eventually_gt_atTop 0] with i hi hw hl he hx
  intro P Q H S w
  let D : Scene := ⟨σ i,Z i,P,Q,H,S,j⟩
  have hD : D.Window (a/2) b (2*B) C := hw P Q H S w
  have hz : 0 < Z i := zero_lt_one.trans hD.large
  have hgt : (X i)^G ≤ (Z i)^(2*G) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow hx,log_rpow hz]
    linarith [mul_le_mul_of_nonneg_left he.1 hG]
  rw [← Real.rpow_mul (by positivity : 0 ≤ (P:ℝ)),div_mul_cancel₀ _ hF.ne']
  intro t ht
  exact (hi P Q H S w).sliding hD.large hD.h_pos (length_small hD hl) (ht.trans hgt)

end LastBlock

end
end AffineElliott
end
