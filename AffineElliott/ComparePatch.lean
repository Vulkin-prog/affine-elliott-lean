module

public import AffineElliott.PatchResidue

/-! # Comparison of a multilinear sum with its periodic approximation -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι J : Type} [Fintype ι] [Fintype J] {u : ι → ℤ} {P : Patch} {M q : ℕ}
    {X Y : ℕ → ℝ} {U T : ℕ → (ι → ℤ) → ℂ}
    {F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ} {f : ℕ → ℕ → ℂ}
    {v : J → ι → ℤ} {g g' : ℕ → J → ℕ → ℂ} {K : Set (ι → ℝ)}

def avg (X : ℕ → ℝ) (U D : ℕ → (ι → ℤ) → ℂ) :=
  fun i => latticeMean (X i) (fun n => U i n * D i n)

def attachLine (u : ι → ℤ) (f : ℕ → ℕ → ℂ) (D : ℕ → (ι → ℤ) → ℂ) :=
  fun i n => f i (u ⬝ᵥ n).toNat * D i n

def supported (K : Set (ι → ℝ)) (X : ℕ → ℝ) (U : ℕ → (ι → ℤ) → ℂ) :=
  ∀ᶠ i in atTop, ∀ n, U i n ≠ 0 → scaled (X i) n ∈ K

def Paired (K : Set (ι → ℝ)) (X Y : ℕ → ℝ) (D E : ℕ → (ι → ℤ) → ℂ) :=
  ∀ {M : ℕ}, 0 < M → ∀ {F : ℕ → (ι → ZMod M) → (ι → ℝ) → ℂ}
    {U T : ℕ → (ι → ℤ) → ℂ}, Test X U F → Test Y T F → supported K X U → supported K Y T →
      Tendsto (fun i => avg X U D i - avg Y T E i) atTop (𝓝 0)

def adjusted (X : ℕ → ℝ) (U : ℕ → (ι → ℤ) → ℂ) (P : Patch) (u : ι → ℤ) (q : ℕ)
    (A : ℕ → ℕ → ℂ) :=
  fun i n => part P u X U i n * P.read q u A i (reduce (P.h*q) n)

theorem supported.adjust (h : supported K X U) (P : Patch) (u : ι → ℤ) (q : ℕ)
    (A : ℕ → ℕ → ℂ) : supported K X (adjusted X U P u q A) :=
  h.mono fun _ hi n hn => hi n (part_mem (left_ne_zero_of_mul hn)).1

theorem adjust_error (hX : Tendsto X atTop atTop) (hM : 0 < M) (ht : Test X U F)
    (hu : u ≠ 0) (hv : ∀ j, Separates u (v j)) (hg : OnDisk g)
    {V : ℕ → ℕ → ℂ} {q : ℕ → ℕ} {A : ℕ → ℕ → ℕ → ℂ} {W : ℕ → ℕ}
    (hb : ∀ᶠ i in atTop, ∀ m, ‖V i m‖ ≤ 1)
    (hr : ∀ᶠ i in atTop, ∀ n m, P.p*n = P.h*m+P.r → f i n = V i m)
    (hp : ∀ᶠ i in atTop, Weight (q (W i)) (A (W i) i))
    (hs : CubeSmall X (Fintype.card J+1) (fun i n => V i n - A (W i) i n)) :
    Tendsto (fun i =>
      avg X (part P u X U) (attachLine u f (fun i => lines v (g i))) i -
      avg X (adjusted X U P u (q (W i)) (A (W i))) (fun i => lines v (g i)) i)
        atTop (𝓝 0) := by
  have hh := patch_vanish hX (Nat.mul_pos hM P.pos) (ht.part P hu) hu hv
    (part_on P u U hX) (g:=fun i j (z : ℤ) => g i j z.toNat)
    (hg.mono fun _ hi j z => hi j _) hs (by
      filter_upwards [hb,hp] with i hi hi' n
      exact (norm_sub_le _ _).trans ((add_le_add (hi n) (hi'.2 n)).trans_eq (by norm_num)))
  apply hh.congr'
  filter_upwards [hX.eventually_ge_atTop 4,hr,hp,(ht.part P hu).finite hX] with i hx hi hi' hfin
  dsimp only [avg,adjusted,attachLine,lines]
  refine Eq.trans ?_ (latticeMean_sub _ (by exact hfin.mul_left _) (by exact (hfin.mul_left _).mul_left _))
  apply latticeMean_congr
  intro n
  by_cases hn : part P u X U i n = 0
  · simp [hn]
  have h := (part_mem hn).2
  rw [hi _ _ (P.index_data hx h).2,Patch.read_eq h hx hi']
  ring

theorem select_zero {D : ℕ → ℕ → ℂ} {R : ℕ → ℕ → Prop}
    (h : ∀ᶠ r in atTop, Tendsto (D r) atTop (𝓝 0) ∧ ∀ᶠ i in atTop, R r i) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧ (∀ᶠ i in atTop, R (W i) i) ∧
      Tendsto (fun i => D (W i) i) atTop (𝓝 0) := by
  have he : ∀ᶠ r in atTop, ∀ᶠ i in atTop, R r i ∧ ‖D r i‖ ≤ 1/((r:ℝ)+1) := by
    filter_upwards [h] with r hr
    refine hr.2.and ?_
    exact (Metric.tendsto_nhds.mp hr.1 _ (by positivity : 0 < 1/((r:ℝ)+1))).mono
      (fun i hi => by simpa using hi.le)
  obtain ⟨W,hW,hw⟩ := slow_selection he
  exact ⟨W,hW,hw.mono fun _ hi => hi.1,tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hw.mono fun _ hi => hi.2)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hW))⟩

theorem paired_patch (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (hM : 0 < M) (ht : Test X U F) (ht' : Test Y T F)
    (hs : supported K X U) (hs' : supported K Y T)
    (hu : u ≠ 0) (hv : ∀ j, Separates u (v j)) (hg : OnDisk g) (hg' : OnDisk g')
    (hp : Paired K X Y (fun i => lines v (g i)) (fun i => lines v (g' i)))
    (L : Ladder X Y P f) :
    Tendsto (fun i => avg X (part P u X U) (attachLine u f (fun i => lines v (g i))) i -
      avg Y (part P u Y T) (attachLine u f (fun i => lines v (g' i))) i) atTop (𝓝 0) := by
  let D := fun r i =>
    avg X (adjusted X U P u (L.period r) (L.A r)) (fun i => lines v (g i)) i -
    avg Y (adjusted Y T P u (L.period r) (L.A r)) (fun i => lines v (g' i)) i
  have hd : ∀ᶠ r in atTop, Tendsto (D r) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, (r:ℝ) ≤ L.limit i ∧ Weight (L.period r) (L.A r i) := by
    filter_upwards [L.periodic] with r hr
    refine ⟨?_,(L.grows.eventually_ge_atTop _).and hr⟩
    exact hp (Nat.mul_pos (Nat.mul_pos hM P.pos) (Nat.mul_pos P.pos (L.pos r)))
      (ht.read P hu hr) (ht'.read P hu hr) (hs.adjust ..) (hs'.adjust ..)
  obtain ⟨W,hW,hw,h⟩ := select_zero hd
  obtain ⟨hx,hy⟩ := L.small W hW (hw.mono fun _ hi => hi.1) (Fintype.card J+1)
  have hw' := hw.mono fun _ hi => hi.2
  have hx' := adjust_error hX hM ht hu hv hg L.bounded L.exact_read
    (W:=W) (q:=L.period) (A:=L.A) hw' hx
  have hy' := adjust_error hY hM ht' hu hv hg' L.bounded L.exact_read
    (W:=W) (q:=L.period) (A:=L.A) hw' hy
  have hh := (hx'.add h).sub hy'
  rw [zero_add,sub_zero] at hh
  apply hh.congr
  intro i
  dsimp only [D]
  ring

theorem paired_line (hK : Body K) (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (hu : Positive K u) (hv : ∀ j, Separates u (v j)) (hg : OnDisk g) (hg' : OnDisk g')
    (hp : Paired K X Y (fun i => lines v (g i)) (fun i => lines v (g' i)))
    (hf : Approx X Y f) :
    Paired K X Y (attachLine u f (fun i => lines v (g i)))
      (attachLine u f (fun i => lines v (g' i))) := by
  intro M hM F U T ht ht' hs hs'
  obtain ⟨c,C,hc,h⟩ := hu.band hK
  obtain ⟨Ω,hΩ⟩ := patches hc C
  have hh := tendsto_finsetSum Ω fun P _ =>
    paired_patch hX hY hM ht ht' hs hs' (hu.nonzero hK) hv hg hg' hp (hf.2 P).some
  rw [sum_const_zero] at hh
  apply hh.congr'
  filter_upwards [hs,hs',ht.finite hX,ht'.finite hY] with i hi hi' hv₁ hv₂
  simp only [sum_sub_distrib,avg]
  rw [partition_mean (fun n hn => hΩ ι u n (X i) (h _ (hi n hn))) hv₁,
    partition_mean (fun n hn => hΩ ι u n (Y i) (h _ (hi' n hn))) hv₂]

end Directions

end
end AffineElliott
end
