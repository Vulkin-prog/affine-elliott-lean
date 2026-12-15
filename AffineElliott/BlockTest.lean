module

public import AffineElliott.LocalEstimates
public import AffineElliott.HaarTail

/-! # Common estimates for local Gowers moments and polynomial tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- An interval statistic and its two factors, with comparison estimates
at the same Gowers order. The exponent describes the response to a
constant scalar on the periodic factor. -/
structure BlockTest {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (d : ℕ) where
  K : ℝ
  D : ℕ
  Kpos : 0 < K
  value : (ℕ → ℂ) → ℕ → ℕ → ℝ
  residue : ℕ → (ℕ → ℂ) → ℝ
  realValue : (Fin k → ℝ) → ℕ → ℕ → ℝ
  bound : ∀ {f : ℕ → ℂ} {u m : ℕ}, 0 < m → (∀ n, ‖f n‖ ≤ 1) →
    |value f u m| ≤ 1
  control : ∀ {f : ℕ → ℂ} {u m : ℕ}, 0 < m → (∀ n, ‖f n‖ ≤ 1) →
    |value f u m| ≤ K * blockGowers (d+1) f u m
  change : ∀ {f g : ℕ → ℂ} {u m : ℕ}, 0 < m → (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
    |value f u m - value g u m| ≤ K * blockGowers (d+1) (fun n => f n - g n) u m
  residue_bound : ∀ {q U}, 0 < q → Weight q U → |residue q U| ≤ 1
  residue_scale : ∀ {q U}, 0 < q → Weight q U → ∀ c : ℂ, ‖c‖ ≤ 1 →
    residue q (fun n => c * U n) = ‖c‖^D * residue q U
  real_bound : Forms a b → ∀ {u : ℕ}, 2*shiftRadius (beta a b) ≤ u →
    ∀ t m, |realValue t u m| ≤ 1 ∧ |realValue t u m| ≤ K * logRoot d a b t u m
  low : Forms a b → ∀ {q : ℕ} {X : ℕ → ℝ} {t : ℕ → Fin k → ℝ}
    {u m : ℕ → ℕ} {U : ℕ → ℕ → ℂ} {B : ℝ}, 0 < q →
    (∀ᶠ i in atTop, Weight q (U i)) → Tendsto X atTop atTop → Tendsto m atTop atTop →
    (∀ᶠ i in atTop, X i ≤ u i) →
    (∀ᶠ i in atTop, localFrequency (beta a b) (t i) (X i) (m i) (d+1) ≤ B) →
    Tendsto (fun i => value (phaseRow (U i) (logPhase a b (t i))) (u i) (m i) -
      residue q (U i) * realValue (t i) (u i) (m i)) atTop (𝓝 0)

variable {k d : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {C : ℝ}

def cubeTest (a : Fin k → ℕ) (b : Fin k → ℤ) (d : ℕ) : BlockTest a b d where
  K := ((2^(d+1):ℕ):ℝ)
  D := 2^(d+1)
  Kpos := by positivity
  value := fun f u m => blockGowers (d+1) f u m ^ (2^(d+1))
  residue := residueMoment (d+1)
  realValue := logMoment d a b
  bound := by
    intro f u m _ hf
    rw [abs_of_nonneg (pow_nonneg (blockGowers_nonneg _ _ _ _) _)]
    exact pow_le_one₀ (blockGowers_nonneg _ _ _ _) (blockGowers_le_one _ _ _ fun _ _ => hf _)
  control := by
    intro f u m _ hf
    have hx := blockGowers_nonneg d f u m
    rw [abs_of_nonneg (pow_nonneg hx _)]
    exact (pow_le_of_le_one hx (blockGowers_le_one _ _ _ fun _ _ => hf _) (by positivity)).trans
      (le_mul_of_one_le_left hx (by exact_mod_cast Nat.one_le_pow (d+1) 2 (by decide)))
  change := by
    intro f g u m _ hf hg
    exact (power_change (blockGowers_nonneg _ _ _ _) (blockGowers_le_one _ _ _ fun _ _ => hf _)
      (blockGowers_nonneg _ _ _ _) (blockGowers_le_one _ _ _ fun _ _ => hg _) _).trans
      (mul_le_mul_of_nonneg_left (blockGowers_change _ _ _ _ _) (Nat.cast_nonneg _))
  residue_bound := fun _ hu => by
    rw [abs_of_nonneg (residueMoment_nonneg _ _ _)]
    exact residueMoment_le _ hu
  residue_scale := fun hq _ c _ => residue_scale hq c _ d
  real_bound := by
    intro ha u hu t m
    obtain ⟨hl,hh⟩ := logMoment_bounds ha hu t d m
    rw [abs_of_nonneg hl]
    exact ⟨hh,(logMoment_le_root ha hu t d m).trans
      (le_mul_of_one_le_left (logRoot_bounds ha hu t d m).1
        (by exact_mod_cast Nat.one_le_pow (d+1) 2 (by decide)))⟩
  low := fun ha {_ _ _ _ _ _ _} hq hU hX hm hu hb => log_low_factor ha hq hU hX hm hu hb

def BlockTest.error (T : BlockTest a b d) (f : ℕ → ℂ) (r : ℝ) (t : Fin k → ℝ) (u m : ℕ) :=
  |T.value f u m - r * T.realValue t u m|

theorem BlockTest.error_bound (T : BlockTest a b d) (ha : Forms a b)
    {f : ℕ → ℂ} {r : ℝ} (hf : ∀ n, ‖f n‖ ≤ 1) (hr : |r| ≤ 1) (t : Fin k → ℝ)
    {u m : ℕ} (hu : 2*shiftRadius (beta a b) ≤ u) (hm : 0 < m) :
    T.error f r t u m ≤ 2 := by
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add (T.bound hm hf)
    ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (T.real_bound ha hu t m).1)).trans_eq
      (by norm_num)

theorem BlockTest.error_control (T : BlockTest a b d) (ha : Forms a b)
    {f : ℕ → ℂ} {r : ℝ} (hf : ∀ n, ‖f n‖ ≤ 1) (hr : |r| ≤ 1) (t : Fin k → ℝ)
    {u m : ℕ} (hu : 2*shiftRadius (beta a b) ≤ u) (hm : 0 < m) :
    T.error f r t u m ≤ T.K * (blockGowers (d+1) f u m + logRoot d a b t u m) := by
  apply (abs_sub _ _).trans
  rw [abs_mul,mul_add]
  exact add_le_add (T.control hm hf)
    ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (T.real_bound ha hu t m).2)

variable {X : ℕ → ℝ} {H : ℕ → ℕ} {t : ℕ → Fin k → ℝ}
    {f g : ℕ → ℕ → ℂ} {r p : ℕ → ℝ}

theorem usable_block (a : Fin k → ℕ) (b : Fin k → ℤ) (hX : Tendsto X atTop atTop) :
    OnBlocks X (fun _ u _ => 2*shiftRadius (beta a b) ≤ u) := by
  filter_upwards [hX.eventually_ge_atTop (2*shiftRadius (beta a b)),hX.eventually_ge_atTop 0]
    with i hx hx' u m hm hu
  exact hx.trans (block_left hx' hm hu)

theorem BlockTest.zero (T : BlockTest a b d) (hX : Tendsto X atTop atTop)
    (hb : ∀ᶠ i in atTop, ∀ n, ‖f i n‖ ≤ 1) (hf : UniformSmall X H C d f) :
    LocalSmall X H C (fun i u m => |T.value (f i) u m|) := by
  apply LocalSmall.mul_le hf hX T.Kpos.le zero_le_one
  filter_upwards [hb] with i hi u m hm _
  exact ⟨T.control hm hi,blockGowers_le_one _ _ _ fun _ _ => hi _⟩

theorem BlockTest.escape (T : BlockTest a b d) (ha : Forms a b) (hX : Tendsto X atTop atTop)
    (hb : ∀ᶠ i in atTop, ∀ n, ‖f i n‖ ≤ 1) (hf : UniformSmall X H C d f)
    (hr : Tendsto r atTop (𝓝 0)) (t : ℕ → Fin k → ℝ) :
    LocalSmall X H C (fun i => T.error (f i) (r i) (t i)) := by
  apply (T.zero hX hb hf).with_constant hX hr zero_le_one
  filter_upwards [usable_block a b hX,hb] with i hi hb' u m hm hu
  refine ⟨(abs_sub _ _).trans (add_le_add le_rfl ?_),T.bound hm hb'⟩
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (T.real_bound ha (hi _ _ hm hu) _ _).1

theorem BlockTest.high (T : BlockTest a b d) (ha : Forms a b) (hX : Tendsto X atTop atTop)
    (hb : ∀ᶠ i in atTop, ∀ n, ‖f i n‖ ≤ 1) (hf : UniformSmall X H C d f)
    (hr : ∀ᶠ i in atTop, |r i| ≤ 1)
    (ht : LocalSmall X H C (fun i => logRoot d a b (t i))) :
    LocalSmall X H C (fun i => T.error (f i) (r i) (t i)) := by
  have he : OnBlocks X (fun i u m => blockGowers (d+1) (f i) u m ≤ 1 ∧
      logRoot d a b (t i) u m ≤ 1) := by
    filter_upwards [usable_block a b hX,hb] with i hi hb' u m hm hu
    exact ⟨blockGowers_le_one _ _ _ fun n _ => hb' n,
      (logRoot_bounds ha (hi _ _ hm hu) _ _ _).2.1⟩
  apply (LocalSmall.add hf ht zero_le_one zero_le_one he).mul_le hX T.Kpos.le
    (add_nonneg zero_le_one zero_le_one)
  filter_upwards [usable_block a b hX,hb,hr,he] with i hi hb' hr' hi' u m hm hu
  exact ⟨T.error_control ha hb' hr' _ (hi _ _ hm hu) hm,
    add_le_add (hi' _ _ hm hu).1 (hi' _ _ hm hu).2⟩

theorem BlockTest.fixed (T : BlockTest a b d) (ha : Forms a b)
    {q : ℕ} {A : ℝ} (hq : 0 < q)
    (hw : ∀ᶠ i in atTop, Weight q (f i)) (hX : Tendsto X atTop atTop)
    (hH : Tendsto H atTop atTop) (ht : ∀ᶠ i in atTop, ∀ j, |t i j| ≤ X i ^ A) (C : ℝ) :
    LocalSmall X H C (fun i => T.error (phaseRow (f i) (logPhase a b (t i)))
      (T.residue q (f i)) (t i)) := by
  apply local_dichotomy hX hH (by norm_num : (0:ℝ) ≤ 2) _
    (fun i m => localFrequency (beta a b) (t i) (X i) m (d+1))
  · intro I u m hi hm hu K hb
    have he := T.low ha (X:=X ∘ I) (t:=t ∘ I) (u:=u) (m:=m) (U:=f ∘ I)
      hq (hi.eventually hw) (hX.comp hi) hm hu hb
    simpa only [abs_zero,BlockTest.error,Function.comp_apply] using he.abs
  · intro I m hi hm hh hb
    have hx := hX.comp hi
    have hw' := hi.eventually hw
    have h₁ := log_local_decay ha (X:=X ∘ I) (H:=m) (t:=t ∘ I) (w:=f ∘ I)
      hx hm hh hq hw' (A:=A) (hi.eventually ht) hb C
    have h₂ := real_local_decay ha (X:=X ∘ I) (H:=m) (t:=t ∘ I) hx hm hh hb C
    exact T.high ha hx (hw'.mono fun _ h => phaseRow_bound h _) h₁
      (r:=fun i => T.residue q (f (I i))) (hw'.mono fun _ h => T.residue_bound hq h) h₂
  · filter_upwards [usable_block a b hX,hw] with i hi hw' u m hm hu
    exact T.error_bound ha (phaseRow_bound hw' _) (T.residue_bound hq hw') _ (hi u m hm hu) hm

theorem BlockTest.transfer (T : BlockTest a b d) (ha : Forms a b) (hX : Tendsto X atTop atTop)
    (hf : ∀ᶠ i in atTop, ∀ n, ‖f i n‖ ≤ 1) (hg : ∀ᶠ i in atTop, ∀ n, ‖g i n‖ ≤ 1)
    (hfg : UniformSmall X H C d (fun i n => f i n - g i n))
    (hp : ∀ᶠ i in atTop, |p i| ≤ 1) (hr : Tendsto (fun i => r i - p i) atTop (𝓝 0))
    (he : LocalSmall X H C (fun i => T.error (g i) (p i) (t i))) :
    LocalSmall X H C (fun i => T.error (f i) (r i) (t i)) := by
  let F := fun i u m => |T.value (f i) u m - T.value (g i) u m|
  let G := fun i => T.error (g i) (p i) (t i)
  have hz : (0:ℝ) ≤ 2 := by norm_num
  have hF : LocalSmall X H C F := by
    apply LocalSmall.mul_le hfg hX T.Kpos.le hz
    filter_upwards [hf,hg] with i hi hj u m hm _
    refine ⟨T.change hm hi hj,blockGowers_le_two _ _ _ fun n _ => ?_⟩
    exact (norm_sub_le _ _).trans ((add_le_add (hi n) (hj n)).trans_eq (by norm_num))
  have hb : OnBlocks X (fun i u m => F i u m ≤ 2 ∧ G i u m ≤ 2) := by
    filter_upwards [hf,hg,hp,usable_block a b hX] with i hi hj hk hh u m hm hu
    exact ⟨(abs_sub _ _).trans ((add_le_add (T.bound hm hi) (T.bound hm hj)).trans_eq (by norm_num)),
      T.error_bound ha hj hk _ (hh u m hm hu) hm⟩
  apply (hF.add he hz hz hb).with_constant hX hr (add_nonneg hz hz)
  filter_upwards [hb,usable_block a b hX] with i hi hh u m hm hu
  refine ⟨?_,add_le_add (hi _ _ hm hu).1 (hi _ _ hm hu).2⟩
  let V := T.realValue (t i) u m
  have hv : |V| ≤ 1 := (T.real_bound ha (hh u m hm hu) _ _).1
  apply (abs_sub_le _ (p i * V) _).trans
  refine add_le_add (abs_sub_le _ (T.value (g i) u m) _) ?_
  rw [← sub_mul,abs_mul,abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) hv

end
end AffineElliott
end
