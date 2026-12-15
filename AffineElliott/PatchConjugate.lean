module

public import AffineElliott.PeriodicPatch

/-! # Conjugation preserves patch approximations and Gowers uniformity -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


namespace Directions
open OAI.Erdos3
variable {X Y : ℕ → ℝ} {P : Patch} {f : ℕ → ℕ → ℂ}

theorem conjugate_norm {H : Type} [AddCommGroup H] (s : ℕ) (Q : Finset H) (f : H → ℂ) :
    finiteSupportGowersNorm s Q (fun n => star (f n)) = finiteSupportGowersNorm s Q f := by
  have he : supportedCubeSum s (Q : Set H) (fun _ n => star (f n)) =
      star (supportedCubeSum s (Q : Set H) (fun _ => f)) := by
    simp only [supportedCubeSum,mixedCubeProduct,conjugationPower_star,star_sum,star_prod]
  unfold finiteSupportGowersNorm
  rw [he]
  rfl

theorem conjugate_iterate {H : Type} [AddCommGroup H] (s : ℕ) (Q : Finset H)
    (f : H → ℂ) (l : ℕ) :
    finiteSupportGowersNorm s Q (fun n => conjugationPower l (f n)) =
    finiteSupportGowersNorm s Q f := by
  induction l with
  | zero => rfl
  | succ l ih => exact (conjugate_norm s Q (fun n => conjugationPower l (f n))).trans ih

theorem conjugate_small {d : ℕ} (hf : CubeSmall X d f) (l : ℕ) :
    CubeSmall X d (fun i n => conjugationPower l (f i n)) := by
  unfold CubeSmall at *
  apply hf.congr
  intro i
  exact (conjugate_iterate _ _ _ l).symm

theorem Quiet.conjugate (hf : Quiet X f) (l : ℕ) :
    Quiet X (fun i n => conjugationPower l (f i n)) := by
  intro P d
  obtain ⟨V,hV,⟨B,hB,hb⟩,he⟩ := hf P d
  refine ⟨_,conjugate_small hV l,⟨B,hB,?_⟩,?_⟩
  · exact hb.mono fun i hi n => (conjugationPower_norm _ _).trans_le (hi n)
  exact he.mono fun i hi n m hm h => congrArg _ (hi n m hm h)

theorem Approx.conjugate (hf : Approx X Y f) (l : ℕ) :
    Approx X Y (fun i n => conjugationPower l (f i n)) := by
  refine ⟨hf.1.mono (fun _ hi n => (conjugationPower_norm _ _).trans_le (hi n)),?_⟩
  intro P
  obtain ⟨L⟩ := hf.2 P
  refine ⟨⟨(fun i n => conjugationPower l (L.V i n)),(fun r i n => conjugationPower l (L.A r i n)),
    L.limit,L.period,L.grows,L.pos,
    L.bounded.mono (fun _ hi n => (conjugationPower_norm _ _).trans_le (hi n)),
    L.exact_read.mono (fun _ hi n m h => congrArg _ (hi n m h)),?_,?_⟩⟩
  · filter_upwards [L.periodic] with r hr
    filter_upwards [hr] with i hi
    exact ⟨fun n => congrArg _ (hi.1 n),fun n => (conjugationPower_norm _ _).trans_le (hi.2 n)⟩
  intro W hW hw d
  obtain ⟨h₁,h₂⟩ := L.small W hW hw d
  simpa only [map_sub] using And.intro (conjugate_small h₁ l) (conjugate_small h₂ l)

end Directions

end
end AffineElliott
end
