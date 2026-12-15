module

public import AffineElliott.Sites
public import AffineElliott.PublicData

/-! # The query list and periodic coefficients depend only on finitely many cuts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- Acceptable multiplicity at the indicated site. -/
def admissibleCount (A : Finset ℕ) (U V : ℝ) (n : ℕ) :=
  U ≤ multiplicityAt A n ∧ multiplicityAt A n ≤ V

/-- List of active dilations. The tests at the side positions are
absorbed into the values of the letters. -/
def queries (A : Finset ℕ) (U V : ℝ) (l r x i : ℕ) :=
  A.filter (fun d => d ∣ x+i ∧ (x+i)/d ∈ Ioc l r ∧ admissibleCount A U V (x+i))

/-- A common period for the counts and the weight after division by d. -/
def queryPeriod (Q M : ℕ) := (2*Q).factorial * M

/-- Multiplication of the two endpoints by each possible dilation,
followed by translation into the coordinate of the starting point. -/
def queryCuts (A : Finset ℕ) (Q l r : ℕ) :=
  insert 0 (((range Q) ×ˢ A).biUnion fun z => {z.2*l-z.1,z.2*r-z.1})

variable {A : Finset ℕ} {Q M l r i d x y : ℕ} {U V : ℝ}

theorem queryPeriod_pos (Q : ℕ) (hM : 0 < M) : 0 < queryPeriod Q M :=
  Nat.mul_pos (Nat.factorial_pos _) hM

theorem queryCuts_size (A : Finset ℕ) (Q l r : ℕ) :
    #(queryCuts A Q l r) ≤ Q * #A * 2 + 1 := by
  apply (card_insert_le _ _).trans
  have hh := card_biUnion_le_card_mul (range Q ×ˢ A)
    (fun z => ({z.2*l-z.1,z.2*r-z.1} : Finset ℕ)) 2 (by
      intro z _
      exact card_le_two)
  rw [card_product,card_range] at hh
  exact Nat.add_le_add_right hh _

theorem query_size (A : Finset ℕ) (U V : ℝ) (l r x i : ℕ) :
    (#(queries A U V l r x i):ℝ) ≤ multiplicityAt A (x+i) := by
  rw [multiplicity_card,Nat.cast_le]
  exact card_le_card (fun d hd => by
    obtain ⟨ha,h⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨ha,h.1⟩)

theorem query_cap (hV : 0 ≤ V) (A : Finset ℕ) (U : ℝ) (l r x i : ℕ) :
    (#(queries A U V l r x i):ℝ) ≤ V := by
  rcases (queries A U V l r x i).eq_empty_or_nonempty with h|⟨d,hd⟩
  · simpa [h] using hV
  exact (query_size _ _ _ _ _ _ _).trans (mem_filter.mp hd).2.2.2.2

theorem query_periodic (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (he : x ≡ y [MOD queryPeriod Q M]) (i : ℕ) :
    multiplicityAt A (x+i) = multiplicityAt A (y+i) :=
  Chowla.Divisors.w_modEq hQ hA ((he.of_dvd (dvd_mul_right _ _)).add_right i)

theorem query_divisor (hd : 0 < d) (hd' : d < 2*Q)
    (he : x ≡ y [MOD queryPeriod Q M]) (i : ℕ) :
    x+i ≡ y+i [MOD d*M] :=
  (he.of_dvd (Nat.mul_dvd_mul_right (Nat.dvd_factorial hd hd'.le) M)).add_right i

theorem query_slice_cut (h : sameSlice (queryPeriod Q M) (queryCuts A Q l r) x y)
    (hi : i ∈ range Q) (hd : d ∈ A) {t : ℕ} (ht : t = l ∨ t = r) :
    x+i ≤ d*t ↔ y+i ≤ d*t := by
  have h₀ := h.2 0 (mem_insert_self _ _)
  have he := h.2 (d*t-i) (mem_insert_of_mem (mem_biUnion.mpr
    ⟨(i,d),mem_product.mpr ⟨hi,hd⟩,by rcases ht with rfl|rfl <;> simp⟩))
  omega

theorem query_slice (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q)
    (h : sameSlice (queryPeriod Q M) (queryCuts A Q l r) x y)
    (hi : i ∈ range Q) :
    queries A U V l r x i = queries A U V l r y i ∧
    ∀ d ∈ queries A U V l r x i, (x+i)/d ≡ (y+i)/d [MOD M] := by
  have hdvd (d : ℕ) (hd : d ∈ A) : d ∣ x+i ↔ d ∣ y+i :=
    (query_divisor (hQ.trans_le (hA d hd).1) (hA d hd).2 h.1 i).dvd_iff (dvd_mul_right _ _)
  constructor
  · unfold queries
    apply filter_congr
    intro d hd
    rw [admissibleCount,admissibleCount,query_periodic hQ hA h.1 i]
    by_cases hx : d ∣ x+i
    · have hy := (hdvd d hd).mp hx
      have hd' := hQ.trans_le (hA d hd).1
      have hc (z t : ℕ) (hz : d ∣ z) : z/d ≤ t ↔ z ≤ d*t := by
        conv_rhs => lhs; rw [← Nat.mul_div_cancel' hz]
        exact (Nat.mul_le_mul_left_iff hd').symm
      simp only [hx,hy,mem_Ioc,true_and,← not_le (a:=_) (b:=l),
        hc _ _ hx,hc _ _ hy,query_slice_cut h hi hd (.inl rfl),query_slice_cut h hi hd (.inr rfl)]
    · simp [hx,← hdvd d hd]
  · intro d hd
    obtain ⟨ha,hx,_⟩ := mem_filter.mp hd
    have hy := (hdvd d ha).mp hx
    have hd' := hQ.trans_le (hA d ha).1
    apply Nat.ModEq.mul_left_cancel' hd'.ne'
    rw [Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hy]
    exact query_divisor hd' (hA d ha).2 h.1 i

end
end AffineElliott
end
