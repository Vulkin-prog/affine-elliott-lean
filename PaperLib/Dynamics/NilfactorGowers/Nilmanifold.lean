/- Adapted from google-deepmind/formal-papers 6fbdced1 (Apache-2.0) for Lean 4.37.0-rc2. See NOTICE. -/
module
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
@[expose] public section
open Subgroup
open scoped Pointwise commutatorElement
namespace Group

section Filtrations
variable {G : Type*} [Group G]

/-- A sequence `F : ℕ → Subgroup G` is a group filtration on `G` if `F 0 = ⊤`, `F 1 = ⊤`, `F` is
antitone, and `⁅F i, F j⁆ ≤ F (i + j)` for all `i, j : ℕ`. -/
def IsFiltration (F : ℕ → Subgroup G) : Prop :=
  F 0 = ⊤ ∧ F 1 = ⊤ ∧ Antitone F ∧ ∀ i j : ℕ, ⁅F i, F j⁆ ≤ F (i + j)

/-- Definitional propositional equality unfolding `Group.IsFiltration`. -/
theorem isFiltration_def (F : ℕ → Subgroup G) :
    IsFiltration F = (F 0 = ⊤ ∧ F 1 = ⊤ ∧ Antitone F ∧ ∀ i j : ℕ, ⁅F i, F j⁆ ≤ F (i + j)) := by rfl

/-- Equivalence unfolding `Group.IsFiltration`. -/
@[simp, grind =] theorem isFiltration_iff (F : ℕ → Subgroup G) :
    IsFiltration F ↔ F 0 = ⊤ ∧ F 1 = ⊤ ∧ Antitone F ∧ ∀ i j : ℕ, ⁅F i, F j⁆ ≤ F (i + j) := by rfl

/-- Every term `F i` of a group filtration is normal in `G`. -/
theorem IsFiltration.normal {F : ℕ → Subgroup G} (hF : IsFiltration F) (i : ℕ) : (F i).Normal := by
  rw [← Subgroup.commutator_top_left_le_iff, ← hF.2.1]
  exact (hF.2.2.2 1 i).trans (hF.2.2.1 (Nat.le_add_left i 1))

end Filtrations

section PolySeq
variable {G : Type*} [Group G]

/-- Discrete right-ratio derivative `(∂_h g)(n) = g(n + h) * (g n)⁻¹` along step `h : ℤ`. -/
def discreteMulDeriv (h : ℤ) (g : ℤ → G) (n : ℤ) : G := g (n + h) * (g n)⁻¹

/-- Definitional unfolding of `Group.discreteMulDeriv`. -/
theorem discreteMulDeriv_def (h : ℤ) (g : ℤ → G) :
    discreteMulDeriv h g = fun n ↦ g (n + h) * (g n)⁻¹ := by rfl

/-- Pointwise evaluation of `Group.discreteMulDeriv`. -/
@[simp, grind =] theorem discreteMulDeriv_apply (h : ℤ) (g : ℤ → G) (n : ℤ) :
    discreteMulDeriv h g n = g (n + h) * (g n)⁻¹ := by rfl

/-- The discrete multiplicative derivative at step `0` is identically `1`. -/
@[simp] theorem discreteMulDeriv_zero (g : ℤ → G) : discreteMulDeriv 0 g = 1 := by ext; simp

/-- The discrete multiplicative derivative of the constant sequence `1` is `1`. -/
@[simp] theorem discreteMulDeriv_one (h : ℤ) : discreteMulDeriv h (1 : ℤ → G) = 1 := by ext; simp

/-- The discrete multiplicative derivative of any constant sequence is `1`. -/
@[simp] theorem discreteMulDeriv_const (h : ℤ) (c : G) :
    discreteMulDeriv h (fun _ : ℤ ↦ c) = 1 := by ext; simp

/-- Iterated discrete right-ratio derivative along a step list `hs : List ℤ`. -/
def iterDiscreteMulDeriv : List ℤ → (ℤ → G) → ℤ → G
  | [], g => g
  | h :: hs, g => iterDiscreteMulDeriv hs (discreteMulDeriv h g)

/-- `Group.iterDiscreteMulDeriv` expressed as a left fold of `Group.discreteMulDeriv`. -/
theorem iterDiscreteMulDeriv_def (hs : List ℤ) (g : ℤ → G) :
    iterDiscreteMulDeriv hs g = hs.foldl (fun u h ↦ discreteMulDeriv h u) g := by
  induction hs generalizing g with | nil => rfl | cons h _hs ih => exact ih (discreteMulDeriv h g)

/-- The iterated discrete derivative along the empty step list is the identity. -/
@[simp, grind =] theorem iterDiscreteMulDeriv_nil (g : ℤ → G) : iterDiscreteMulDeriv [] g = g := by
  rfl

/-- Step unfolding of `Group.iterDiscreteMulDeriv` on a non-empty step list `h :: hs`. -/
@[simp, grind =] theorem iterDiscreteMulDeriv_cons (h : ℤ) (hs : List ℤ) (g : ℤ → G) :
    iterDiscreteMulDeriv (h :: hs) g = iterDiscreteMulDeriv hs (discreteMulDeriv h g) := by rfl

/-- Concatenating step lists composes `Group.iterDiscreteMulDeriv`. -/
@[simp, grind =] theorem iterDiscreteMulDeriv_append (hs₁ hs₂ : List ℤ) (g : ℤ → G) :
    iterDiscreteMulDeriv (hs₁ ++ hs₂) g =
      iterDiscreteMulDeriv hs₂ (iterDiscreteMulDeriv hs₁ g) := by
  induction hs₁ generalizing g with | nil => rfl | cons h _hs₁ ih => exact ih (discreteMulDeriv h g)

/-- Any iterated discrete derivative of the constant sequence `1` equals `1`. -/
@[simp] theorem iterDiscreteMulDeriv_one (hs : List ℤ) :
    iterDiscreteMulDeriv hs (1 : ℤ → G) = 1 := by
  induction hs with
  | nil => rfl
  | cons h hs ih => rw [iterDiscreteMulDeriv_cons, discreteMulDeriv_one, ih]

/-- Commutation of iterated discrete derivatives with time translation `n ↦ g (n + m)`. -/
theorem iterDiscreteMulDeriv_shift (hs : List ℤ) (g : ℤ → G) (m n : ℤ) :
    iterDiscreteMulDeriv hs (fun k ↦ g (k + m)) n = iterDiscreteMulDeriv hs g (n + m) := by
  induction hs generalizing g n with
  | nil => rfl
  | cons h hs ih =>
    have hstep : discreteMulDeriv h (fun k ↦ g (k + m)) = fun k ↦ discreteMulDeriv h g (k + m) := by
      ext k; simp [discreteMulDeriv_apply, add_right_comm]
    rw [iterDiscreteMulDeriv_cons, iterDiscreteMulDeriv_cons, hstep, ih]

/-- Discrete Hall–Petresco polynomial sequence predicate adapted to `F : ℕ → Subgroup G`:
`iterDiscreteMulDeriv hs g n ∈ F hs.length` for every `hs : List ℤ` and `n : ℤ`. -/
def IsPolySeq (F : ℕ → Subgroup G) (g : ℤ → G) : Prop :=
  ∀ (hs : List ℤ) (n : ℤ), iterDiscreteMulDeriv hs g n ∈ F hs.length

/-- Definitional propositional equality unfolding `Group.IsPolySeq`. -/
theorem isPolySeq_def (F : ℕ → Subgroup G) (g : ℤ → G) :
    IsPolySeq F g = ∀ (hs : List ℤ) (n : ℤ), iterDiscreteMulDeriv hs g n ∈ F hs.length := by rfl

/-- Equivalence unfolding `Group.IsPolySeq`. -/
@[simp, grind =] theorem isPolySeq_iff (F : ℕ → Subgroup G) (g : ℤ → G) :
    IsPolySeq F g ↔ ∀ (hs : List ℤ) (n : ℤ), iterDiscreteMulDeriv hs g n ∈ F hs.length := by rfl

/-- Constant sequence `1 : ℤ → G` belongs to `Poly(ℤ, F)` for any subgroup sequence `F`. -/
theorem IsPolySeq.one (F : ℕ → Subgroup G) : IsPolySeq F 1 := by
  intro hs n; rw [iterDiscreteMulDeriv_one]; exact one_mem _

/-- Every constant sequence `n ↦ c` belongs to `Poly(ℤ, F)` for any group filtration `F`. -/
theorem isPolySeq_const {F : ℕ → Subgroup G} (hF : IsFiltration F) (c : G) :
    IsPolySeq F (fun _ : ℤ ↦ c) := by
  rintro (_ | ⟨h, hs⟩) n
  · rw [List.length_nil, hF.1]; exact Subgroup.mem_top _
  · rw [iterDiscreteMulDeriv_cons, discreteMulDeriv_const, iterDiscreteMulDeriv_one]
    exact one_mem _

/-- Every affine homomorphism trajectory `n ↦ a ^ n * x₀` belongs to `Poly(ℤ, F)` for any group
filtration `F`. -/
theorem isPolySeq_zpow_mul {F : ℕ → Subgroup G} (hF : IsFiltration F) (a x₀ : G) :
    IsPolySeq F (fun n : ℤ ↦ a ^ n * x₀) := by
  rintro (_ | ⟨h₁, hs⟩) n
  · rw [List.length_nil, hF.1]; exact Subgroup.mem_top _
  · have hd₁ : discreteMulDeriv h₁ (fun k : ℤ ↦ a ^ k * x₀) = fun _ : ℤ ↦ a ^ h₁ := by
      ext k; simp only [discreteMulDeriv_apply, zpow_add]; group
    rw [iterDiscreteMulDeriv_cons, hd₁]
    rcases hs with _ | ⟨h₂, hs⟩
    · rw [List.length_singleton, hF.2.1]; exact Subgroup.mem_top _
    · rw [iterDiscreteMulDeriv_cons, discreteMulDeriv_const, iterDiscreteMulDeriv_one]
      exact one_mem _

/-- Time-shift invariance of `Group.IsPolySeq` under `n ↦ g (n + m)`. -/
theorem IsPolySeq.shift {F : ℕ → Subgroup G} {g : ℤ → G} (hg : IsPolySeq F g) (m : ℤ) :
    IsPolySeq F (fun n : ℤ ↦ g (n + m)) := by
  intro hs n; rw [iterDiscreteMulDeriv_shift]; exact hg hs (n + m)

/-- Every product of consecutive integers `n * (n - 1)` is divisible by `2`, guarding Euclidean
integer division `(n * (n - 1)) / 2`. -/
theorem two_dvd_mul_sub_one (n : ℤ) : 2 ∣ n * (n - 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private lemma mul_sub_one_ediv_two_add (n h : ℤ) :
    (n + h) * (n + h - 1) / 2 = n * (n - 1) / 2 + h * n + h * (h - 1) / 2 := by
  obtain ⟨a, ha⟩ := two_dvd_mul_sub_one n; obtain ⟨b, hb⟩ := two_dvd_mul_sub_one h
  have hsum : (n + h) * (n + h - 1) = 2 * (a + h * n + b) := by
    calc (n + h) * (n + h - 1) = n * (n - 1) + 2 * (h * n) + h * (h - 1) := by ring
      _ = 2 * (a + h * n + b) := by rw [ha, hb]; ring
  rw [hsum, ha, hb, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

/-- **Central quadratic binomial polynomiality**: for any group filtration `F` and central
`z ∈ F 2` (`z ∈ Subgroup.center G`), `n ↦ z ^ (n * (n - 1) / 2)` belongs to `Poly(ℤ, F)`. -/
theorem isPolySeq_central_binomial {F : ℕ → Subgroup G} (hF : IsFiltration F) {z : G}
    (hz₂ : z ∈ F 2) (hzc : z ∈ Subgroup.center G) :
    IsPolySeq F (fun n : ℤ ↦ z ^ (n * (n - 1) / 2)) := by
  rintro (_ | ⟨h₁, hs⟩) n
  · rw [List.length_nil, hF.1]; exact Subgroup.mem_top _
  · have hd₁ : discreteMulDeriv h₁ (fun k : ℤ ↦ z ^ (k * (k - 1) / 2)) =
        fun k : ℤ ↦ z ^ (h₁ * k + h₁ * (h₁ - 1) / 2) := by
      ext k; simp only [discreteMulDeriv_apply]
      rw [mul_sub_one_ediv_two_add k h₁, add_assoc, zpow_add]
      have hcomm : z ^ (k * (k - 1) / 2) * z ^ (h₁ * k + h₁ * (h₁ - 1) / 2) =
          z ^ (h₁ * k + h₁ * (h₁ - 1) / 2) * z ^ (k * (k - 1) / 2) :=
        Subgroup.mem_center_iff.mp (Subgroup.zpowers_le.mpr hzc ⟨_, rfl⟩) _
      rw [hcomm, mul_inv_cancel_right]
    rw [iterDiscreteMulDeriv_cons, hd₁]
    rcases hs with _ | ⟨h₂, hs⟩
    · exact hF.2.2.1 (by decide : 1 ≤ 2) (zpow_mem hz₂ _)
    · have hd₂ : discreteMulDeriv h₂ (fun k : ℤ ↦ z ^ (h₁ * k + h₁ * (h₁ - 1) / 2)) =
          fun _ : ℤ ↦ z ^ (h₁ * h₂) := by
        ext k; simp only [discreteMulDeriv_apply]
        rw [(by ring : h₁ * (k + h₂) + h₁ * (h₁ - 1) / 2 = h₁ * h₂ + (h₁ * k + h₁ * (h₁ - 1) / 2)),
          zpow_add, mul_inv_cancel_right]
      rw [iterDiscreteMulDeriv_cons, hd₂]
      rcases hs with _ | ⟨h₃, hs⟩
      · exact zpow_mem hz₂ (h₁ * h₂)
      · rw [iterDiscreteMulDeriv_cons, discreteMulDeriv_const, iterDiscreteMulDeriv_one]
        exact one_mem _

private def IsTruncPolySeq (F : ℕ → Subgroup G) (m M : ℕ) (u : ℤ → G) : Prop :=
  ∀ (hs : List ℤ), hs.length ≤ M → ∀ n : ℤ, iterDiscreteMulDeriv hs u n ∈ F (m + hs.length)

private lemma isTruncPolySeq_zero (F : ℕ → Subgroup G) (m : ℕ) (u : ℤ → G) :
    IsTruncPolySeq F m 0 u ↔ ∀ n : ℤ, u n ∈ F m :=
  ⟨fun h n ↦ by simpa using h [] le_rfl n, fun h hs hlen n ↦ by
    rcases hs with _ | _ <;> [simpa using h n; simp at hlen]⟩

private lemma isTruncPolySeq_succ (F : ℕ → Subgroup G) (m M : ℕ) (u : ℤ → G) :
    IsTruncPolySeq F m (M + 1) u ↔
      (∀ n : ℤ, u n ∈ F m) ∧ ∀ h : ℤ, IsTruncPolySeq F (m + 1) M (discreteMulDeriv h u) :=
  ⟨fun hu ↦ ⟨fun n ↦ by simpa using hu [] (Nat.zero_le _) n, fun h hs hlen n ↦ by
      simpa [Nat.add_assoc, Nat.add_comm 1] using hu (h :: hs) (Nat.succ_le_succ hlen) n⟩,
    fun ⟨hu0, hud⟩ hs hlen n ↦ by
      rcases hs with _ | ⟨h, hs⟩
      · simpa using hu0 n
      · simpa [Nat.add_assoc, Nat.add_comm 1] using hud h hs (Nat.le_of_succ_le_succ hlen) n⟩

private lemma isTruncPolySeq_of_succ {F : ℕ → Subgroup G} {m M : ℕ} {u : ℤ → G}
    (hu : IsTruncPolySeq F m (M + 1) u) : IsTruncPolySeq F m M u :=
  fun hs hlen n ↦ hu hs (Nat.le_succ_of_le hlen) n

private lemma isTruncPolySeq_mono_weight {F : ℕ → Subgroup G} (hF : IsFiltration F)
    {m₁ m₂ M : ℕ} (hm : m₁ ≤ m₂) {u : ℤ → G} (hu : IsTruncPolySeq F m₂ M u) :
    IsTruncPolySeq F m₁ M u :=
  fun hs hlen n ↦ hF.2.2.1 (Nat.add_le_add_right hm hs.length) (hu hs hlen n)

private lemma isTruncPolySeq_shift {F : ℕ → Subgroup G} {m M : ℕ} {u : ℤ → G}
    (hu : IsTruncPolySeq F m M u) (k : ℤ) : IsTruncPolySeq F m M (fun n ↦ u (n + k)) := by
  intro hs hlen n; rw [iterDiscreteMulDeriv_shift]; exact hu hs hlen (n + k)

private lemma discreteMulDeriv_mul_eq (h : ℤ) (u v : ℤ → G) :
    discreteMulDeriv h (u * v) =
      (fun n ↦ ⁅u (n + h), discreteMulDeriv h v n⁆) * discreteMulDeriv h v *
        discreteMulDeriv h u := by
  ext n; simp only [Pi.mul_apply, discreteMulDeriv_apply, commutatorElement_def]; group

private lemma discreteMulDeriv_inv_eq (h : ℤ) (u : ℤ → G) :
    discreteMulDeriv h u⁻¹ =
      (fun n ↦ ⁅(fun k ↦ u (k + h))⁻¹ n, (discreteMulDeriv h u)⁻¹ n⁆) *
        (discreteMulDeriv h u)⁻¹ := by
  ext n; simp only [Pi.mul_apply, Pi.inv_apply, discreteMulDeriv_apply, commutatorElement_def]
  group

private lemma discreteMulDeriv_commutator_eq (h : ℤ) (u v : ℤ → G) :
    discreteMulDeriv h (fun k ↦ ⁅u k, v k⁆) =
      (fun n ↦ ⁅discreteMulDeriv h u n, ⁅u n, v (n + h)⁆⁆) *
      (fun n ↦ ⁅u n, discreteMulDeriv h v n⁆) *
      (fun n ↦ ⁅discreteMulDeriv h v n, ⁅u n, v n⁆⁆) *
      (fun n ↦ ⁅⁅u n, v n⁆, ⁅discreteMulDeriv h u n, v (n + h)⁆⁆) *
      (fun n ↦ ⁅discreteMulDeriv h u n, v (n + h)⁆) := by
  ext n
  have hu : u (n + h) = discreteMulDeriv h u n * u n := by simp only [discreteMulDeriv_apply]; group
  have hv : v (n + h) = discreteMulDeriv h v n * v n := by simp only [discreteMulDeriv_apply]; group
  simp only [Pi.mul_apply, discreteMulDeriv_apply]; rw [hu, hv]; simp only [commutatorElement_def]
  group

private theorem truncPolySeq_closure {F : ℕ → Subgroup G} (hF : IsFiltration F) :
    ∀ M : ℕ,
      (∀ m : ℕ, IsTruncPolySeq F m M 1 ∧
        (∀ {u v : ℤ → G}, IsTruncPolySeq F m M u → IsTruncPolySeq F m M v →
          IsTruncPolySeq F m M (u * v)) ∧
        (∀ {u : ℤ → G}, IsTruncPolySeq F m M u → IsTruncPolySeq F m M u⁻¹)) ∧
      (∀ m r : ℕ, ∀ {u v : ℤ → G},
        IsTruncPolySeq F m M u → IsTruncPolySeq F r M v →
          IsTruncPolySeq F (m + r) M (fun n ↦ ⁅u n, v n⁆))
  | 0 => ⟨fun m ↦ ⟨(isTruncPolySeq_zero F m 1).mpr fun _ ↦ one_mem _,
      fun hu hv ↦ (isTruncPolySeq_zero F m _).mpr fun n ↦
        mul_mem ((isTruncPolySeq_zero F m _).mp hu n) ((isTruncPolySeq_zero F m _).mp hv n),
      fun hu ↦ (isTruncPolySeq_zero F m _).mpr fun n ↦
        inv_mem ((isTruncPolySeq_zero F m _).mp hu n)⟩,
    fun m r _ _ hu hv ↦ (isTruncPolySeq_zero F (m + r) _).mpr fun n ↦
      hF.2.2.2 m r (Subgroup.commutator_mem_commutator
        ((isTruncPolySeq_zero F m _).mp hu n) ((isTruncPolySeq_zero F r _).mp hv n))⟩
  | M + 1 => by
    obtain ⟨ih_grp, ih_comm⟩ := truncPolySeq_closure hF M
    refine ⟨fun m ↦ ⟨fun hs _ n ↦ by rw [iterDiscreteMulDeriv_one]; exact one_mem _,
      fun {u v} hu hv ↦ ?_, fun {u} hu ↦ ?_⟩, fun m r u v hu hv ↦ ?_⟩
    · have huM := isTruncPolySeq_of_succ hu; rw [isTruncPolySeq_succ] at hu hv ⊢
      refine ⟨fun n ↦ mul_mem (hu.1 n) (hv.1 n), fun h ↦ ?_⟩; rw [discreteMulDeriv_mul_eq]
      have hc := isTruncPolySeq_mono_weight hF (by omega : m + 1 ≤ m + (m + 1))
        (ih_comm m (m + 1) (isTruncPolySeq_shift huM h) (hv.2 h))
      exact (ih_grp (m + 1)).2.1 ((ih_grp (m + 1)).2.1 hc (hv.2 h)) (hu.2 h)
    · have huM := isTruncPolySeq_of_succ hu; rw [isTruncPolySeq_succ] at hu ⊢
      refine ⟨fun n ↦ inv_mem (hu.1 n), fun h ↦ ?_⟩; rw [discreteMulDeriv_inv_eq]
      have hdu_inv := (ih_grp (m + 1)).2.2 (hu.2 h)
      have hc := isTruncPolySeq_mono_weight hF (by omega : m + 1 ≤ m + (m + 1))
        (ih_comm m (m + 1) ((ih_grp m).2.2 (isTruncPolySeq_shift huM h)) hdu_inv)
      exact (ih_grp (m + 1)).2.1 hc hdu_inv
    · have huM := isTruncPolySeq_of_succ hu; have hvM := isTruncPolySeq_of_succ hv
      rw [isTruncPolySeq_succ] at hu hv ⊢
      refine ⟨fun n ↦ hF.2.2.2 m r (Subgroup.commutator_mem_commutator (hu.1 n) (hv.1 n)),
        fun h ↦ ?_⟩
      rw [discreteMulDeriv_commutator_eq]
      have hv_sh := isTruncPolySeq_shift hvM h; have huv := ih_comm m r huM hvM
      have hdu_vsh := ih_comm (m + 1) r (hu.2 h) hv_sh
      have t1 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ (m + 1) + (m + r))
        (ih_comm (m + 1) (m + r) (hu.2 h) (ih_comm m r huM hv_sh))
      have t2 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ m + (r + 1))
        (ih_comm m (r + 1) huM (hv.2 h))
      have t3 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ (r + 1) + (m + r))
        (ih_comm (r + 1) (m + r) (hv.2 h) huv)
      have t4 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ (m + r) + (m + 1 + r))
        (ih_comm (m + r) (m + 1 + r) huv hdu_vsh)
      have t5 := isTruncPolySeq_mono_weight hF (by omega : m + r + 1 ≤ m + 1 + r) hdu_vsh
      exact (ih_grp (m + r + 1)).2.1 ((ih_grp (m + r + 1)).2.1
        ((ih_grp (m + r + 1)).2.1 ((ih_grp (m + r + 1)).2.1 t1 t2) t3) t4) t5

private lemma isPolySeq_iff_forall_isTruncPolySeq (F : ℕ → Subgroup G) (g : ℤ → G) :
    IsPolySeq F g ↔ ∀ M : ℕ, IsTruncPolySeq F 0 M g :=
  ⟨fun hg _ hs _ n ↦ by simpa using hg hs n, fun h hs n ↦ by simpa using h hs.length hs le_rfl n⟩

/-- **Lazard–Leibniz multiplication closure**: for any group filtration `F` (without assuming
finite degree), `f * g ∈ Poly(ℤ, F)` whenever `f, g ∈ Poly(ℤ, F)`. -/
theorem IsPolySeq.mul {F : ℕ → Subgroup G} (hF : IsFiltration F) {f g : ℤ → G}
    (hf : IsPolySeq F f) (hg : IsPolySeq F g) : IsPolySeq F (f * g) :=
  (isPolySeq_iff_forall_isTruncPolySeq F _).mpr fun M ↦
    ((truncPolySeq_closure hF M).1 0).2.1
      ((isPolySeq_iff_forall_isTruncPolySeq F f).mp hf M)
      ((isPolySeq_iff_forall_isTruncPolySeq F g).mp hg M)

/-- **Lazard–Leibniz inversion closure**: for any group filtration `F` (without assuming finite
degree), `f⁻¹ ∈ Poly(ℤ, F)` whenever `f ∈ Poly(ℤ, F)`. -/
theorem IsPolySeq.inv {F : ℕ → Subgroup G} (hF : IsFiltration F) {f : ℤ → G}
    (hf : IsPolySeq F f) : IsPolySeq F f⁻¹ :=
  (isPolySeq_iff_forall_isTruncPolySeq F _).mpr fun M ↦
    ((truncPolySeq_closure hF M).1 0).2.2 ((isPolySeq_iff_forall_isTruncPolySeq F f).mp hf M)
end PolySeq
end Group
