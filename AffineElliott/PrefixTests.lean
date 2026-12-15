module

public import AffineElliott.Katai
public import AffineElliott.FiniteEdges
public import Chowla.StepDrop.Native

/-! # Excluding a vertical mode by the fixed-prime criterion -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


open Chowla Chowla.Direct Chowla.Terminal Chowla.StepDrop Chowla.Pair
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct BigOperators NNReal
namespace FH

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {T : Nil G}

open Levels MarkedGraph
variable {D : ℕ → Scene} {r : ℝ}

def SimpleTest (r : ℝ) (f : Word) :=
  ∃ (l u m : ℕ) (w : Word), 0 < m ∧ (m:ℝ) ≤ exp r ∧
    Function.Periodic w m ∧ (∀ n, ‖w n‖ ≤ 1) ∧
    ∀ n, f n = if n ∈ Ico l u then w n else 0

def tested (D : Scene) := @Band.F D.sig D.S (Band.mark D.U) D.j

/-- The assumptions used in the dimension induction. No complete
multiplicativity and no estimate for growing primes are needed. -/
structure PrefixData (D : ℕ → Scene) : Prop where
  start : ∀ i, (D i).X = 1
  pos : ∀ i, 0 < (D i).h
  growing : Tendsto (fun i => (D i).h) atTop atTop
  factor : ∃ (U : ℕ → Word) (l v : ℕ → ℕ) (a M : ℕ), 0 < a ∧
    (∀ i n, 0 < n → ‖U i n‖ ≤ 1) ∧
    (∀ p : ℕ, p.Prime → (p:ZMod a) = 1 → M < p → ∀ᶠ i in atTop, PrimeRule (U i) p) ∧
    ∀ i n, tested (D i) n = if n ∈ Ico (l i) (v i) then U i n else 0
  simple : ∀ r : ℝ, ∀ᶠ i in atTop, ∀ f, (D i).Large (exp r) 1 f → ¬ SimpleTest r f

theorem PrefixData.height (h : PrefixData D) (i : ℕ) : 0 < (D i).Y := by
  rw [Scene.Y,MarkedGraph.height,position,h.start]
  have := h.pos i
  positivity

theorem PrefixData.obtain_one (h : PrefixData D) {i : ℕ} {P : ℕ → Word → Prop}
    (he : (D i).Many (exp r) P) : ∃ f, P 1 f ∧ (D i).Large (exp r) 1 f := by
  obtain ⟨V,hV,hd,hf⟩ := he.data
  have hn : V.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at hd
    exact (h.height i).not_ge hd
  obtain ⟨u,hu⟩ := hn
  have hi : (D i).X ≤ u ∧ u < 2*(D i).X := hV.extent ⟨u,hu⟩
  rw [h.start] at hi
  have hu' : u = 1 := by omega
  subst u
  exact hf _ hu

theorem prefix_eq (n : ℕ) : Ico 1 (1+n) = Ioc 0 n := by
  ext j
  rw [mem_Ico,mem_Ioc]
  omega

theorem overlap_eq {n p q : ℕ} {f : Word} (hz : f 0 = 0) :
    overlap (n+1) f f p q = primePair n f q p := by
  unfold overlap primePair
  have he : Ioc 0 n = (range (n+1)).erase 0 := by
    ext i
    rw [mem_Ioc,mem_erase,mem_range]
    omega
  rw [he]
  rw [← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos n) : 0 ∈ range (n+1))]
  simp only [MarkedGraph.pair,mul_zero,hz,zero_mul,zero_add]

/-- Cut the test, preserving precisely the orbit to which factorization
will be applied. The original multiplier remains uncut. -/
theorem cut_native {f : Word} {h l v : ℕ} (hf : Native G h r 1 f T) :
    Native G h r 1 (fun n => if n ∈ Ico l v then f n else 0) T := by
  obtain ⟨a,b,m,ha,hab,hb,hm,hb',w,hw,hb'',he⟩ := hf.data
  let x := min b (max a l)
  let y := max x (min b v)
  refine ⟨hf.complexity,hf.norm,x,y,m,by unfold x;omega,le_max_left ..,
    by unfold y x;omega,hm,hb',w,hw,hb'',fun n => ?_⟩
  simp only [he,mem_Ico,x,y]
  split_ifs <;> first | rfl | omega

theorem PrefixData.large_overlap (G : Geometry s d) (h : PrefixData D) (r : ℝ) :
    ∃ (A : Finset ℕ) (ε : ℝ), 0 < ε ∧ (∀ p ∈ A, 0 < p) ∧
      ∀ᶠ i in atTop, ∀ f T, (D i).Large (exp r) 1 f → Native G (D i).h r 1 f T →
        ∃ g, Native G (D i).h r 1 g T ∧ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ε*(D i).h ≤
          ‖MarkedGraph.overlap ((D i).h+1) g g p q‖ := by
  obtain ⟨U,l,v,a,M,ha,hu,hp,heq⟩ := h.factor
  obtain ⟨A,ε,hε,hA,he⟩ := fixed_prime_criterion ha M (exp_pos (-r))
  have hr := (eventually_all_finset A).mpr fun p h' =>
    hp p (hA p h').1 (hA p h').2.1 (hA p h').2.2
  refine ⟨A,ε,hε,fun p hp => (hA p hp).1.pos,?_⟩
  filter_upwards [h.growing.eventually he,hr] with i hi h' f T hf hn
  let g := fun n => if n ∈ Ico (l i) (v i) then f n else 0
  have hne (n) (h : g n ≠ 0) : f n ≠ 0 := fun e => h (by simp [g,e])
  have hz (n) (h : (D i).h < n) : g n = 0 :=
    by_contra fun e => by have := (hf.support n (hne _ e)).2;omega
  have h0 : g 0 = 0 := by_contra fun e => (by have := (hf.support 0 (hne _ e)).1;omega)
  have hb (n) : ‖g n‖ ≤ 1 := by unfold g;split;exact hf.bounded n;simp
  have he' (n) : tested (D i) n * f n = U i n * g n := by
    simp only [heq,g];split <;> simp
  have hc := hf.corr
  change ((D i).h:ℝ) ≤ exp r * ‖∑ n ∈ Ico 1 (1+(D i).h), tested (D i) n * f n‖ at hc
  simp only [prefix_eq,he'] at hc
  have hc' : exp (-r)*(D i).h ≤ ‖∑ n ∈ Ioc 0 (D i).h, U i n * g n‖ := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    exact hc
  obtain ⟨q,hq,p,hp,hqp,hg⟩ := hi _ _ (hu i) h' (fun n _ => hb n) hz hc'
  exact ⟨g,cut_native hn,p,hp,q,hq,Ne.symm hqp,by rw [overlap_eq h0];exact hg.le⟩

def VerticalMany (D : Scene) (G : Geometry s d) (r : ℝ) :=
  D.Many (exp r) (fun u f => ∃ t : Nil G, Native G D.h r u f t ∧ CenterMode G t)

theorem no_vertical (h : PrefixData D) (ha : Admissible G)
    (hs : 1 ≤ s) (hn : NoApprox D G r) :
    ∀ᶠ i in atTop, ¬VerticalMany (D i) G r := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨A,ε,hε,hA,he⟩ := h.large_overlap G r
  let Q : ℝ := ((s:ℝ)+1)⁻¹
  have hQ : 0 < Q := by unfold Q;positivity
  have hQ' : Q ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  let a := max (max r 2) (-log (ε*Q))
  have ha : 2 ≤ a := (le_max_right ..).trans (le_max_left ..)
  have hr : r ≤ a := (le_max_left ..).trans (le_max_left ..)
  have hb : exp (-a) ≤ ε*Q := by
    rw [← le_log_iff_exp_le (by positivity),neg_le]
    exact le_max_right ..
  obtain ⟨c,hc,hcrit⟩ := StepDrop.criterion.{0} s
  obtain ⟨C,_,hC⟩ := Pair.factorization hc hcrit
  let R := (a+C)^C
  have ht : ∀ᶠ i in atTop, exp R ≤ ((s:ℝ)+1)*(D i).h := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp h.growing).eventually_ge_atTop (exp R)]
      with i hi
    exact hi.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by simp))
  have hpairs : ∀ᶠ i in atTop, ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      ∀ f T, Native G (D i).h r 1 f T → (D i).Large (exp r) 1 f → CenterMode G T →
      ¬ Factored G (D i).h 1 1 p q T T (((s:ℝ)+1)*(D i).h) R := by
    refine (eventually_all_finset _).mpr fun p hp => (eventually_all_finset _).mpr fun q hq => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ e => (e hpq).elim
    exact (hn.no_edge hs h.pos hpq (hA q hq) R).mono fun _ e _ => e
  filter_upwards [he,ht,hpairs] with i hi hl hh hm
  obtain ⟨f,⟨T,hf,hv⟩,hg⟩ := h.obtain_one hm
  obtain ⟨g,hg',p,hp,q,hq,hpq,hb'⟩ := hi f T hg hf
  apply hh p hp q hq hpq f T hf hg hv
  have eq : width (D i).h Q = ((s:ℝ)+1)*(D i).h := by unfold width Q;rw [div_inv_eq_mul,mul_comm]
  rw [← eq]
  refine hC (N:=(D i).h+1) w hw (hg'.mono hr) (hg'.mono hr) hQ
    (hQ'.trans (by exact_mod_cast hA q hq)) ha hb (by rw [eq];exact hl) ?_
  refine le_trans ?_ hb'
  rw [width,mul_assoc,mul_div_cancel₀ _ hQ.ne']

end FH

end
end AffineElliott
end
