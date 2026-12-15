module

public import AffineElliott.ShiftSampling

/-! # Removal of a common divisor from an array prefix -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


variable {X : ℕ → ℝ} {F G : ℕ → ℂ} {K : ℝ} {f ω : ℕ → ℕ → ℂ}
    {p q a : ℕ} {r x : ℝ}

theorem negligible.congr (h : negligible X F) (he : ∀ᶠ i in atTop, F i = G i) :
    negligible X G := by
  intro ε hε
  filter_upwards [h ε hε,he] with i hi hi'
  rwa [← hi']

theorem negligible.mul_bound (h : negligible X F)
    (hg : ∀ᶠ i in atTop, ‖G i‖ ≤ K) :
    negligible X (fun i => G i * F i) := by
  intro ε hε
  filter_upwards [h (ε/(|K|+1)) (by positivity),hg] with i hi hg'
  rw [norm_mul]
  refine (mul_le_mul (hg'.trans ((le_abs_self _).trans (by linarith))) hi (norm_nonneg _)
    (by positivity : 0 ≤ |K|+1)).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : |K|+1 ≠ 0)]

theorem negligible.scale (h : negligible X F) (c : ℂ) :
    negligible X (fun i => c * F i) :=
  h.mul_bound (K:=‖c‖) (G:=fun _ => c) (Eventually.of_forall fun _ => le_rfl)

theorem negligible.sub (h : negligible X F) (hg : negligible X G) :
    negligible X (fun i => F i - G i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using negligible_add h (hg.scale (-1))

theorem negligible_of_bound (hX : Tendsto X atTop atTop)
    (h : ∀ᶠ i in atTop, ‖F i‖ ≤ K) : negligible X F := by
  intro ε hε
  filter_upwards [hX.eventually_ge_atTop (K/ε),h] with i hi h'
  exact h'.trans (by linarith [(div_le_iff₀ hε).mp hi])

def classSum (g : ℕ → ℂ) (x : ℝ) (q a : ℕ) :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with n%q = a, g n

def ClassPrefixes (X : ℕ → ℝ) (f : ℕ → ℕ → ℂ) :=
  ∀ q : ℕ, 0 < q → ∀ a < q, ∀ r : ℝ, 0 < r →
    negligible X (fun i => classSum (f i) (r*X i) q a)

theorem classSum_mul {g : ℕ → ℂ} {c : ℂ}
    (hp : 0 < p) (hg : ∀ n, 0 < n → g (p*n) = c*g n)
    (hx : 0 < x) (hr : 0 < r) (q a : ℕ) :
    classSum g (r*x) (p*q) (p*a) = c * classSum g (r/p*x) q a := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hm (m : ℕ) : p*m ≤ ⌊r*x⌋₊ ↔ m ≤ ⌊r/p*x⌋₊ := by
    rw [Nat.le_floor_iff (by positivity),Nat.le_floor_iff (by positivity),Nat.cast_mul,
      div_mul_eq_mul_div,le_div_iff₀ hp',mul_comm (p:ℝ)]
  unfold classSum
  rw [mul_sum]
  symm
  refine sum_bij (fun m _ => p*m) ?_ (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e) ?_ ?_
  · intro m hm'
    obtain ⟨h,e⟩ := mem_filter.mp hm'
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos hp hl,(hm m).mpr hu⟩,by rw [Nat.mul_mod_mul_left,e]⟩
  · intro n hn
    obtain ⟨h,e⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    have hd : p ∣ n := (Nat.dvd_mod_iff (dvd_mul_right p q)).mp (e ▸ dvd_mul_right p a)
    obtain ⟨m,rfl⟩ := hd
    rw [Nat.mul_mod_mul_left] at e
    exact ⟨m,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hl,(hm m).mp hu⟩,
      Nat.eq_of_mul_eq_mul_left hp e⟩,rfl⟩
  exact fun m hm' => (hg m (mem_Ioc.mp (mem_filter.mp hm').1).1).symm

theorem nonunit_classes (hX : Tendsto X atTop atTop) (hd : FixedDilations f ω)
    (hq : 0 < q)
    (ih : ∀ b < q, 0 < b → ∀ c < b, ∀ r : ℝ, 0 < r →
      negligible X (fun i => classSum (f i) (r*X i) b c))
    (ha : a < q) (hc : ¬ a.Coprime q) (hr : 0 < r) :
    negligible X (fun i => classSum (f i) (r*X i) q a) := by
  obtain ⟨p,hp,⟨c,rfl⟩,⟨b,rfl⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hb : 0 < b := Nat.pos_of_mul_pos_left hq
  have hl : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
  have h := ih b hl hb c (lt_of_mul_lt_mul_left' ha) (r/p) (by have := hp.pos; positivity)
  have h' := hd p hp.pos
  apply (h.mul_bound (G:=fun i => ω i p) (K:=1) (h'.mono fun _ e => e.1.le)).congr
  filter_upwards [h',hX.eventually_gt_atTop 0] with i he hx
  exact (classSum_mul hp.pos he.2 hx hr b c).symm

end
end AffineElliott
end
