module

public import AffineElliott.ComparePatch

/-! # Adding independent arithmetic directions to a pair of lattice averages -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
variable {ι J : Type} [Fintype ι] [Fintype J] {v : J → ι → ℤ} {K : Set (ι → ℝ)}
    {g g' : ℕ → J → ℕ → ℂ} {X Y : ℕ → ℝ} {S : Finset J} {j : J}

def omitLines (S : Finset J) (v : J → ι → ℤ) (g : ℕ → J → ℕ → ℂ) :=
  fun i => lines v (fun j => if j ∈ S then (fun _ => 1) else g i j)

def others (j : J) (S : Finset J) (g : ℕ → J → ℕ → ℂ) :=
  fun i (l : Other j) => if l.val ∈ S then (fun _ => 1) else g i l.val

omit [Fintype J] in
theorem others_disk (hg : OnDisk g) (j : J) (S : Finset J) : OnDisk (others j S g) := by
  filter_upwards [hg] with i hi l n
  unfold others
  split
  · exact norm_one.le
  exact hi _ n

theorem omit_insert (g : ℕ → J → ℕ → ℂ) (v : J → ι → ℤ) (j : J) (S : Finset J) :
    omitLines (insert j S) v g =
    fun i => lines (fun l : Other j => v l.val) (others j S g i) := by
  funext i n
  rw [omitLines,lines,prod_single j]
  simp only [mem_insert,true_or,ite_true,one_mul,lines,others]
  refine prod_congr rfl fun l _ => ?_
  simp [l.property]

theorem omit_attach (g : ℕ → J → ℕ → ℂ) (v : J → ι → ℤ) (hj : j ∉ S) :
    omitLines S v g = attachLine (v j) (fun i => g i j)
      (fun i => lines (fun l : Other j => v l.val) (others j S g i)) := by
  funext i n
  rw [omitLines,lines,prod_single j,ite_eq_right hj]
  rfl

theorem paired_complete (hK : Body K) (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (hv : Independent v) (hu : ∀ j, Positive K (v j)) (hg : OnDisk g) (hg' : OnDisk g')
    (ha : ∀ j ∈ S, Approx X Y (fun i => g i j)) (he : ∀ j ∈ S, ∀ i, g' i j = g i j)
    (hp : Paired K X Y (omitLines S v g) (omitLines S v g')) :
    Paired K X Y (fun i => lines v (g i)) (fun i => lines v (g' i)) := by
  induction S using Finset.induction_on with
  | empty =>
    unfold omitLines at hp
    simp only [notMem_empty,ite_false] at hp
    exact hp
  | @insert j S hj ih =>
    apply ih (fun l hl => ha l (mem_insert_of_mem hl)) (fun l hl => he l (mem_insert_of_mem hl))
    rw [omit_insert,omit_insert] at hp
    rw [omit_attach g v hj,omit_attach g' v hj,funext (he j (mem_insert_self ..))]
    exact paired_line hK hX hY (hu j) (fun l : Other j => hv j l.val l.property.symm)
      (others_disk hg j S) (others_disk hg' j S) hp (ha j (mem_insert_self ..))

theorem paired_unit (K : Set (ι → ℝ)) (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop) :
    Paired K X Y (fun _ _ => 1) (fun _ _ => 1) := by
  intro M hM F U T ht ht' _ _
  let _ : NeZero M := ⟨hM.ne'⟩
  simpa only [avg,mul_one,sub_sub_sub_cancel_right,sub_self] using (ht.mean hX).sub (ht'.mean hY)

theorem paired_product (hK : Body K) (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (hv : Independent v) (hu : ∀ j, Positive K (v j))
    (ha : ∀ j, Approx X Y (fun i => g i j)) :
    Paired K X Y (fun i => lines v (g i)) (fun i => lines v (g i)) := by
  have hd : OnDisk g := eventually_all.mpr fun j => (ha j).1
  apply paired_complete (S:=univ) hK hX hY hv hu hd hd (fun j _ => ha j) (fun _ _ _ => rfl)
  have he : omitLines univ v g = fun _ _ => 1 := by
    funext i n
    simp [omitLines,lines]
  rw [he]
  intro M hM
  exact paired_unit K hX hY hM

end Directions

end
end AffineElliott
end
