/- Modified for complex arrays and Lean 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
module

public import Chowla.Sample.Public
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting possible descriptions

The public label records a residue and the fixed predictor's tests per
divisor. A list of bounded length records all sampled sites and their finite codes.
-/

@[expose] public section
open Filter Finset Chowla.Law Chowla.Divisors
noncomputable section
namespace Chowla.Sample

private abbrev ListCode (K H N : ℕ) := Fin N → Option (↥(sites H) × Fin K)

private theorem listCode_card {H K N : ℕ} (hk : K ≤ H) :
    Fintype.card (ListCode K H N) ≤ (9*H+1)^(2*N) := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, sites_card, Fintype.card_fin, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

variable {K : ℕ} {code : ℕ → ℕ → Fin K}

private def Listed {H N : ℕ} (a : ℤ → Fin K) (M : Finset ℤ) (l : ListCode K H N) : Prop :=
  ∀ j ∈ M, ∃ t : Fin N, ∃ p : ↥(sites H) × Fin K,
    l t = some p ∧ p.1.val = j ∧ p.2 = a j

private def Honest {H N : ℕ} (a : ℤ → Fin K) (M : Finset ℤ) (l : ListCode K H N) : Prop :=
  ∀ (t : Fin N) p, l t = some p → p.1.val ∈ M ∧ p.2 = a p.1.val

private theorem exists_list {M : Finset ℤ} {H N : ℕ} (hM : M ⊆ sites H)
    (hN : M.card ≤ N) (a : ℤ → Fin K) :
    ∃ l : ListCode K H N, Listed a M l ∧ Honest a M l := by
  let entry : M → ↥(sites H) × Fin K :=
    fun j => (⟨j.val,hM j.property⟩, a j.val)
  let l : ListCode K H N := fun t => if ht : t.val < M.card then
    some (entry (M.equivFin.symm ⟨t.val,ht⟩)) else none
  refine ⟨l, ?_, ?_⟩
  · intro j hj
    let z : M := ⟨j,hj⟩
    let t := M.equivFin z
    refine ⟨⟨t.val,t.isLt.trans_le hN⟩, entry z, ?_,rfl,rfl⟩
    dsimp only [l]
    rw [dite_eq_left t.isLt]
    exact congrArg (fun j => some (entry j)) (M.equivFin.symm_apply_apply z)
  · intro t p he
    unfold l at he
    split at he
    next ht =>
      have e := Option.some.inj he
      subst p
      exact ⟨(M.equivFin.symm ⟨t.val,ht⟩).property, rfl⟩
    next => contradiction


private theorem list_subset {H N : ℕ} {a b : ℤ → Fin K}
    {l : ListCode K H N} {M M' : Finset ℤ} (h : Listed a M l) (h' : Honest b M' l) :
    ∀ j ∈ M, j ∈ M' ∧ a j = b j := by
  intro j hj
  obtain ⟨t,p,hp,hj',hs⟩ := h j hj
  obtain ⟨ha,hb⟩ := h' t p hp
  exact ⟨hj' ▸ ha, hs.symm.trans (hb.trans (congrArg b hj'))⟩

private abbrev Table (A : Finset ℕ) (H r : ℕ) :=
  ↥A → Fin (H+1) × Fin ((H+1)^r)

private theorem table_card (A : Finset ℕ) (H r : ℕ) :
    Fintype.card (Table A H r) = (H+1)^((r+1)*A.card) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, pow_mul, pow_succ']

private theorem small_range {κ α : Type*} [Fintype κ]
    (p : ℕ → ℕ → κ) (f : ℕ → ℕ → α)
    (h : ∀ X n Y m, p X n = p Y m → f X n = f Y m) :
    ∃ B : Finset α, (∀ X n, f X n ∈ B) ∧ (∀ a ∈ B, ∃ X n, f X n = a) ∧
      B.card ≤ Fintype.card κ := by
  classical
  have rep (j : κ) : ∃ y : ℕ × ℕ, (∃ X n, p X n = j) → p y.1 y.2 = j := by
    by_cases hj : ∃ X n, p X n = j
    · obtain ⟨X,n,e⟩ := hj
      exact ⟨(X,n), fun _ => e⟩
    exact ⟨(0,0), fun he => (hj he).elim⟩
  choose y hy using rep
  refine ⟨univ.image (fun j => f (y j).1 (y j).2), ?_, ?_, card_image_le.trans_eq card_univ⟩
  · intro X n
    exact mem_image.mpr ⟨p X n, mem_univ _, h _ _ X n (hy _ ⟨X,n,rfl⟩)⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact ⟨_,_,rfl⟩


variable {A : Finset ℕ} {J : Finset ℚ} {D Q H N r : ℕ}
    {g : Obs} {θ U V : ℝ}

private theorem table_exists (h : Setup A D J Q H) (hp : PublicAt code J g r) :
    ∃ T : ℕ, ∃ p : ℕ → ℕ → Table A H r, ∀ X n Y m, T ≤ X → T ≤ Y → p X n = p Y m →
      ∀ i < H, divisors A (n+i) = divisors A (m+i) ∧
      ∀ d ∈ divisors A (n+i), (∀ j ∈ queries J i d, signAt code X n j = signAt code Y m j) →
        value g X (n+i) d = value g Y (m+i) d := by
  have le (d : A) : d.val ≤ H := (h.hA _ d.property).2.le.trans h.hH
  choose N l hl using fun d : A =>
    hp H d.val (h.divpos d.property) (le d) (h.clear d.property)
  let p : ℕ → ℕ → Table A H r := fun X n d =>
    (⟨n % d.val, (Nat.mod_lt _ (h.divpos d.property)).trans_le ((le d).trans (Nat.le_succ _))⟩,
      l d X n)
  let T := ∑ d : A, N d
  have hT (d : A) : N d ≤ T := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ d)
  refine ⟨T,p, ?_⟩
  intro X n Y m hX hY he i hi
  have e (d : ℕ) (hd : d ∈ A) : d ∣ n+i ↔ d ∣ m+i := by
    have ep : n % d = m % d :=
      congrArg (fun z => z.1.val) (congrFun he ⟨d,hd⟩)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      ← Nat.mod_add_mod, ep, Nat.mod_add_mod]
  refine ⟨filter_congr e, ?_⟩
  intro d hd hj
  obtain ⟨hdA,hdn⟩ := mem_filter.mp hd
  have ee := hl ⟨d,hdA⟩ X n Y m i ((hT _).trans hX) ((hT _).trans hY) hi hdn ((e d hdA).mp hdn)
    (congrArg Prod.snd (congrFun he ⟨d,hdA⟩)) hj
  exact congrArg (L d * ·) ee

private theorem word_range (h : Setup A D J Q H) (hp : PublicAt code J g r) (hk : K ≤ H) (θ : ℝ)
    (M : ℕ → ℕ → Finset ℤ) (hM : ∀ X n, M X n ⊆ sites H ∧ (M X n).card ≤ N) :
    ∃ T : ℕ, ∃ B : Finset (Fin H → ℝ),
      (∀ X n, (fun i : Fin H => word A J θ g (max T X) n (M (max T X) n) i) ∈ B) ∧
      (∀ v ∈ B, ∀ i, |v i| ≤ 1) ∧
      B.card ≤ (H+1)^((r+1)*(2*Q)) * (9*H+1)^(2*N) := by
  obtain ⟨T,p,hp'⟩ := table_exists h hp
  choose l hl hh using fun X n => exists_list (hM X n).1 (hM X n).2 (signAt code X n)
  let P := fun X n => (p X n, l X n)
  let f := fun X n (i : Fin H) => word A J θ g X n (M X n) i
  have hc (X n Y m : ℕ) (hx : T ≤ X) (hy : T ≤ Y) (he : P X n = P Y m) : f X n = f Y m := by
    have el : l X n = l Y m := congrArg Prod.snd he
    have hs := list_subset (hl X n) (el.symm ▸ hh Y m)
    have hs' := list_subset (hl Y m) (el ▸ hh X n)
    have eM : M X n = M Y m :=
      Subset.antisymm (fun j hj => (hs j hj).1) (fun j hj => (hs' j hj).1)
    funext i
    obtain ⟨e,ev⟩ := hp' X n Y m hx hy (congrArg Prod.fst he) i i.isLt
    dsimp only [f, word]
    rw [← divisors_card, ← divisors_card, ← e, ← eM]
    congr 2
    refine sum_congr rfl fun d hd => ?_
    by_cases eq : queries J i d ⊆ M X n
    · rw [ev d hd (fun j hj => (hs j (eq hj)).2)]
    · simp only [probe, hit, ite_eq_right eq, zero_div, mul_zero]
  obtain ⟨B,hB,hv,hc'⟩ := small_range (fun X => P (max T X))
    (fun X => f (max T X)) (fun X n Y m => hc _ _ _ _ (le_max_left ..) (le_max_left ..))
  refine ⟨T,B,hB,?_,hc'.trans ?_⟩
  · intro v hmem i
    obtain ⟨X,n,rfl⟩ := hv _ hmem
    exact abs_word ..
  · have ha : A ⊆ range (2*Q) := fun _ hd => mem_range.mpr (h.hA _ hd).2
    rw [Fintype.card_prod, table_card]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _
      ((card_le_card ha).trans_eq (card_range _)))) (listCode_card hk)

/-- The code length is uniform in the input stage. The pointwise error
bound holds at all sites once the stage reaches the dilation thresholds. -/
theorem sparse_dictionary (h : Setup A D J Q H) (hg : UnitBound g)
    (hp : PublicAt code J g r) (hk : K ≤ H)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) :
    ∃ B : Finset (Fin H → ℝ), ∃ a : ℕ → ℕ → Fin H → ℝ,
      (∀ X n, a X n ∈ B) ∧ (∀ v ∈ B, ∀ i, |v i| ≤ 1) ∧
      B.card ≤ (H+1)^((r+1)*(2*Q)) * (9*H+1)^(2*slots A D H U θ) ∧
      ∀ᶠ X in atTop, ∀ n, (∑ i : Fin H, W A U V (n+i:ℕ) *
        (clean A D J U g X (n+i) - a X n i)^2) ≤
          4*H * ((J.card:ℝ)^2 / (U * θ^J.card)) := by
  choose M hM hN he using sparse_choice h hg hU hθ hθ' V
  obtain ⟨T,B,hB,hv,hc⟩ := word_range h hp hk θ M (fun X n => ⟨hM X n,hN X n⟩)
  refine ⟨B,fun X n i => word A J θ g (max T X) n (M (max T X) n) i,hB,hv,hc,?_⟩
  filter_upwards [eventually_ge_atTop T] with X hX n
  rw [max_eq_right hX]
  have e := he X n
  unfold cost at e
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

end Chowla.Sample
