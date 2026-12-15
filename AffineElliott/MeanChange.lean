module

public import AffineElliott.CompareProduct

/-! # All-order patch uniformity implies insensitivity of weighted means -/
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

theorem avg_change_one {j : J} (hK : Body K) (hX : Tendsto X atTop atTop)
    (hM : 0 < M) (ht : Test X U F) (hs : supported K X U)
    (ha : Independent v) (hp : ∀ l, Positive K (v l)) (hg : OnDisk g)
    (hq : Quiet X (fun i n => g i j n - g' i j n))
    (he : ∀ i l, l ≠ j → g i l = g' i l) :
    Tendsto (fun i => avg X U (fun i => lines v (g i)) i -
      avg X U (fun i => lines v (g' i)) i) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,h⟩ := (hp j).band hK
  have hband : InBand X U (v j) c C := hs.mono fun _ hi n hn => h _ (hi n hn)
  have hh := quiet_line hX hM ht ((hp j).nonzero hK)
    (v:=fun l : Other j => v l.val) (fun l => ha _ _ l.property.symm) hc hband
    (g:=fun i (l : Other j) (z : ℤ) => g i l.val z.toNat)
    (hg.mono fun _ hi l _ => hi l.val _) hq
  apply hh.congr'
  filter_upwards [ht.finite hX] with i hi
  refine Eq.trans ?_ (latticeMean_sub _ (by exact hi.mul_left _) (by exact hi.mul_left _))
  apply latticeMean_congr
  intro n
  have he' (l : Other j) := he i l.val l.property
  simp only [lines,prod_single j,he',sub_mul,mul_sub]

theorem avg_change (hK : Body K) (hX : Tendsto X atTop atTop)
    (hM : 0 < M) (ht : Test X U F) (hs : supported K X U)
    (ha : Independent v) (hp : ∀ l, Positive K (v l)) (hg : OnDisk g) (hg' : OnDisk g')
    (hq : ∀ j, Quiet X (fun i n => g i j n - g' i j n)) :
    Tendsto (fun i => avg X U (fun i => lines v (g i)) i -
      avg X U (fun i => lines v (g' i)) i) atTop (𝓝 0) := by
  let W := fun (S : Finset J) i j => if j ∈ S then g' i j else g i j
  have hd (S) : OnDisk (W S) := by
    filter_upwards [hg,hg'] with i hi hi' j n
    unfold W
    split
    · exact hi' j n
    exact hi j n
  have hh (S : Finset J) : Tendsto (fun i => avg X U (fun i => lines v (g i)) i -
      avg X U (fun i => lines v (W S i)) i) atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty => simp [W]
    | @insert j S hj ih =>
      have h₁ := avg_change_one (j:=j) hK hX hM ht hs ha hp (hd S)
        (g':=W (insert j S)) (by simpa only [W,ite_eq_right hj,mem_insert_self,ite_true] using hq j)
        (by intro i l hl; simp [W,hl])
      simpa only [zero_add,sub_add_sub_cancel] using ih.add h₁
  simpa only [W,mem_univ,ite_true] using hh univ

end Directions

end
end AffineElliott
end
