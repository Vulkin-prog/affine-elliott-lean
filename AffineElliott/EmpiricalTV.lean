module

public import AffineElliott.Model

/-! # Total variation between a joint empirical law and the product of its marginals -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {α β γ : Type*} {I S : Finset α} {f : α → β} {g : α → γ} {D : ℝ}

def eventHits (I : Finset α) (f : α → β) (E : Set β) := I.filter fun n => f n ∈ E

theorem eventHits_mem {E : Set β} {n : α} : n ∈ eventHits I f E ↔ n ∈ I ∧ f n ∈ E :=
  mem_filter

def frequency (I : Finset α) (f : α → β) (E : Set β) : ℝ :=
  ((eventHits I f E).card:ℝ) / I.card

def eventGap (I : Finset α) (f : α → β) (g : α → γ) (E : Set (β × γ)) :=
  frequency I (fun n => (f n,g n)) E - frequency (I ×ˢ I) (fun p => (f p.1,g p.2)) E

/-- Supremum over all events, with independent draws from the same sample
in the second law. This is the convention with maximum distance one. -/
def empiricalTV (I : Finset α) (f : α → β) (g : α → γ) :=
  sSup (Set.range fun E => |eventGap I f g E|)

theorem frequency_range (I : Finset α) (f : α → β) (E : Set β) :
    0 ≤ frequency I f E ∧ frequency I f E ≤ 1 := by
  unfold frequency eventHits
  exact ⟨by positivity,div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)⟩

theorem eventGap_le (I : Finset α) (f : α → β) (g : α → γ) (E : Set (β × γ)) :
    |eventGap I f g E| ≤ 1 := by
  have h := frequency_range I (fun n => (f n,g n)) E
  have h' := frequency_range (I ×ˢ I) (fun p => (f p.1,g p.2)) E
  rw [eventGap,abs_le]
  constructor <;> linarith

theorem empiricalTV_le (I : Finset α) (f : α → β) (g : α → γ) : empiricalTV I f g ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E,rfl⟩
  exact eventGap_le _ _ _ _

theorem event_le_empiricalTV (I : Finset α) (f : α → β) (g : α → γ) (E : Set (β × γ)) :
    eventGap I f g E ≤ empiricalTV I f g := by
  refine (le_abs_self _).trans (le_csSup ?_ (Set.mem_range_self E))
  exact ⟨1,by rintro _ ⟨U,rfl⟩; exact eventGap_le _ _ _ _⟩

theorem independent_frequency [DecidableEq β] [DecidableEq γ]
    (hi : I.Nonempty) {E : Finset (β × γ)} (hc : E.card ≤ I.card)
    (hf : ∀ e ∈ E, ((I.filter fun n => f n = e.1).card:ℝ) ≤ D)
    (hg : ∀ e ∈ E, ((I.filter fun n => g n = e.2).card:ℝ) ≤ D) :
    frequency (I ×ˢ I) (fun p => (f p.1,g p.2)) E ≤ D^2 / I.card := by
  let F (p : α × α) := (f p.1,g p.2)
  let J := eventHits (I ×ˢ I) F E
  have hm : Set.MapsTo F (J:Set (α × α)) (E:Set (β × γ)) :=
    fun _ hp => (eventHits_mem.mp hp).2
  have hb (e : β × γ) (he : e ∈ E) :
      ((J.filter fun p => F p = e).card:ℝ) ≤ D^2 := by
    have hs : (J.filter fun p => F p = e) ⊆
        (I.filter fun n => f n = e.1) ×ˢ (I.filter fun n => g n = e.2) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      obtain ⟨hp,hq⟩ := mem_product.mp (eventHits_mem.mp hp).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hp,congrArg Prod.fst h⟩,
        mem_filter.mpr ⟨hq,congrArg Prod.snd h⟩⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (hf _ he) (hg _ he) (by positivity) ((Nat.cast_nonneg _).trans (hf _ he))
  have hJ : (J.card:ℝ) ≤ I.card*D^2 := by
    rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
    apply (sum_le_card_nsmul _ _ _ hb).trans
    rw [nsmul_eq_mul]
    gcongr
  have hp : 0 < (I.card:ℝ) := Nat.cast_pos.mpr hi.card_pos
  change (J.card:ℝ)/((I ×ˢ I).card:ℝ) ≤ _
  rw [card_product,Nat.cast_mul]
  exact (div_le_div_of_nonneg_right hJ (by positivity)).trans_eq (by field_simp)

/-- A large subset with small individual fibres suffices. Its image can
contain collisions, so no reconstruction argument is needed for the bound. -/
theorem empiricalTV_lower [DecidableEq β] [DecidableEq γ]
    (hi : I.Nonempty) (hs : S ⊆ I)
    (hf : ∀ n ∈ S, ((I.filter fun m => f m = f n).card:ℝ) ≤ D)
    (hg : ∀ n ∈ S, ((I.filter fun m => g m = g n).card:ℝ) ≤ D) :
    (S.card:ℝ)/I.card - D^2/I.card ≤ empiricalTV I f g := by
  let E := S.image (fun n => (f n,g n))
  apply le_trans _ (event_le_empiricalTV I f g E)
  refine sub_le_sub ?_ (independent_frequency hi (E:=E) (card_image_le.trans (card_le_card hs)) ?_ ?_)
  · apply div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    exact fun n hn => eventHits_mem.mpr ⟨hs hn,mem_image_of_mem _ hn⟩
  · intro e he
    obtain ⟨n,hn,rfl⟩ := mem_image.mp he
    exact hf n hn
  intro e he
  obtain ⟨n,hn,rfl⟩ := mem_image.mp he
  exact hg n hn

end
end AffineElliott
end
