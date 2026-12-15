module

public import AffineElliott.CompareProduct

/-! # Preserving weighted cancellation when independent arithmetic factors are inserted -/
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
    {w : ℕ → (ι → ZMod M) → ℂ}

def markedTest (U : ℕ → (ι → ℤ) → ℂ) (w : ℕ → (ι → ZMod M) → ℂ) :=
  fun i n => U i n * w i (reduce M n)

def Silent (K : Set (ι → ℝ)) (X : ℕ → ℝ) (w : ℕ → (ι → ZMod M) → ℂ)
    (D : ℕ → (ι → ℤ) → ℂ) :=
  ∀ {q : ℕ}, 0 < q → ∀ {H : ℕ → (ι → ZMod q) → (ι → ℝ) → ℂ} {U : ℕ → (ι → ℤ) → ℂ},
    Test X U H → supported K X U → Tendsto (avg X (markedTest U w) D) atTop (𝓝 0)

theorem silent_patch (hX : Tendsto X atTop atTop) (hM : 0 < M) (hw : BoundedWeight w)
    (hq : 0 < q) {H : ℕ → (ι → ZMod q) → (ι → ℝ) → ℂ} (ht : Test X U H)
    (hs : supported K X U) (hu : u ≠ 0) (hv : ∀ j, Separates u (v j)) (hg : OnDisk g)
    (hp : Silent K X w (fun i => lines v (g i))) (L : Ladder X X P f) :
    Tendsto (avg X (part P u X (markedTest U w)) (attachLine u f (fun i => lines v (g i))))
      atTop (𝓝 0) := by
  let D := fun r =>
    avg X (adjusted X (markedTest U w) P u (L.period r) (L.A r)) (fun i => lines v (g i))
  have hd : ∀ᶠ r in atTop, Tendsto (D r) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, (r:ℝ) ≤ L.limit i ∧ Weight (L.period r) (L.A r i) := by
    filter_upwards [L.periodic] with r hr
    refine ⟨?_,(L.grows.eventually_ge_atTop _).and hr⟩
    have hh := hp (Nat.mul_pos (Nat.mul_pos hq P.pos) (Nat.mul_pos P.pos (L.pos r)))
      (ht.read P hu hr) (hs.adjust ..)
    apply hh.congr
    intro i
    apply latticeMean_congr
    intro n
    dsimp only [adjusted,markedTest,part]
    ring
  obtain ⟨W,hW,hw',h⟩ := select_zero hd
  have hx := (L.small W hW (hw'.mono fun _ hi => hi.1) (Fintype.card J+1)).1
  have he := adjust_error hX (Nat.mul_pos hq hM) (ht.periodic hw) hu hv hg L.bounded L.exact_read
    (W:=W) (q:=L.period) (A:=L.A) (hw'.mono fun _ hi => hi.2) hx
  have h₁ := he.add h
  rw [zero_add] at h₁
  apply h₁.congr
  intro i
  unfold D markedTest
  exact sub_add_cancel ..

theorem silent_line (hK : Body K) (hX : Tendsto X atTop atTop) (hM : 0 < M)
    (hw : BoundedWeight w) (hu : Positive K u) (hv : ∀ j, Separates u (v j)) (hg : OnDisk g)
    (hp : Silent K X w (fun i => lines v (g i))) (hf : Approx X X f) :
    Silent K X w (attachLine u f (fun i => lines v (g i))) := by
  intro q hq H U ht hs
  obtain ⟨c,C,hc,h⟩ := hu.band hK
  obtain ⟨Ω,hΩ⟩ := patches hc C
  have hh := tendsto_finsetSum Ω fun P _ =>
    silent_patch hX hM hw hq ht hs (hu.nonzero hK) hv hg hp (hf.2 P).some
  rw [sum_const_zero] at hh
  apply hh.congr'
  filter_upwards [hs,(ht.periodic hw).finite hX] with i hi hf'
  exact (partition_mean (U:=markedTest U w)
    (fun n hn => hΩ ι u n (X i) (h _ (hi n (left_ne_zero_of_mul hn)))) hf' _).symm

theorem silent_complete (hK : Body K) (hX : Tendsto X atTop atTop) (hM : 0 < M)
    (hw : BoundedWeight w) (hv : Independent v) (hu : ∀ j, Positive K (v j)) (hg : OnDisk g)
    {S : Finset J} (ha : ∀ j ∈ S, Approx X X (fun i => g i j))
    (hp : Silent K X w (omitLines S v g)) :
    Silent K X w (fun i => lines v (g i)) := by
  induction S using Finset.induction_on with
  | empty =>
    unfold omitLines at hp
    simp only [notMem_empty,ite_false] at hp
    exact hp
  | @insert j S hj ih =>
    apply ih (fun l hl => ha l (mem_insert_of_mem hl))
    rw [omit_insert] at hp
    rw [omit_attach g v hj]
    exact silent_line hK hX hM hw (hu j) (fun l : Other j => hv j l.val l.property.symm)
      (others_disk hg j S) hp (ha j (mem_insert_self ..))

end Directions

end
end AffineElliott
end
