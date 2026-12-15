module

public import AffineElliott.Katai
public import AffineElliott.Progression

/-! # Exact support transport for primes congruent to one -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
@[expose] public section


/-- The integer correction to the slope-p transformation on the original variable. -/
def primeOffset (a : ℕ) (b : ℤ) (p : ℕ) : ℤ := (((p-1)/a:ℕ) : ℤ) * b

def primeArg (a : ℕ) (b : ℤ) (p : ℕ) := lin p (primeOffset a b p)

def doubleRow (a : ℕ) (b : ℤ) (p q : ℕ) (G : ℕ → ℂ) (n : ℕ) :=
  G (primeArg a b p n) * conj (G (primeArg a b q n))

namespace Katai
variable {a p q N : ℕ} {b : ℤ} {I J : Finset ℕ} {g D : ℕ → ℂ}

def maps (a : ℕ) (b : ℤ) (N : ℕ) (I : Finset ℕ) :=
  ∀ n ∈ I, lin a b n ∈ Ioc 0 N

/-- The preimage condition concerns integer positions, including negative ones. -/
def covers (a : ℕ) (b : ℤ) (p : ℕ) (I J : Finset ℕ) :=
  ∀ n ∈ I, ∀ x : ℤ, (p:ℤ)*x + primeOffset a b p = n → 0 ≤ x ∧ x.toNat ∈ J

def transport (a : ℕ) (b : ℤ) (I : Finset ℕ) (g : ℕ → ℂ) (u : ℕ) : ℂ :=
  if h : ∃ n ∈ I, lin a b n = u then g h.choose else 0

theorem transport_at (ha : 0 < a) (hI : maps a b N I) {n : ℕ} (hn : n ∈ I) :
    transport a b I g (lin a b n) = g n := by
  have h : ∃ m ∈ I, lin a b m = lin a b n := ⟨n,hn,rfl⟩
  rw [transport,dite_eq_left h,lin_strict_on ha
    (mem_Ioc.mp (hI _ h.choose_spec.1)).1 h.choose_spec.2]

theorem transport_disk (hg : ∀ n ∈ I, ‖g n‖ ≤ 1) (u : ℕ) :
    ‖transport a b I g u‖ ≤ 1 := by
  rw [transport]
  split
  next h => exact hg _ h.choose_spec.1
  · simp

theorem transport_zero (hI : maps a b N I) (u : ℕ) (hu : N < u) :
    transport a b I g u = 0 := by
  rw [transport,dite_eq_right]
  rintro ⟨n,hn,rfl⟩
  exact hu.not_ge (mem_Ioc.mp (hI _ hn)).2

theorem transport_sum (ha : 0 < a) (hI : maps a b N I) (D g : ℕ → ℂ) :
    (∑ u ∈ Ioc 0 N, D u * transport a b I g u) =
    ∑ n ∈ I, D (lin a b n) * g n := by
  symm
  refine sum_of_injOn (lin a b) (fun i hi _ _ e => lin_strict_on ha
    (mem_Ioc.mp (hI i hi)).1 e) (fun i hi => hI i hi) ?_ ?_
  · intro u _ hu
    rw [transport,dite_eq_right,mul_zero]
    exact fun ⟨i,hi,e⟩ => hu ⟨i,hi,e⟩
  · intro n hn
    rw [transport_at ha hI hn]

theorem offset_eq (hp : 0 < p) (he : (p:ZMod a) = 1) :
    (a:ℤ) * (((p-1)/a:ℕ):ℤ) + 1 = p := by
  have h : a ∣ p-1 := (Nat.modEq_iff_dvd' hp).mp
    ((ZMod.natCast_eq_natCast_iff ..).mp (by simpa using he.symm))
  exact_mod_cast (show a*((p-1)/a)+1 = p by rw [Nat.mul_div_cancel' h];omega)

theorem arg_eq (hp : 0 < p) (he : (p:ZMod a) = 1) (x : ℤ) :
    (a:ℤ) * (p*x + primeOffset a b p) + b = p*((a:ℤ)*x+b) := by
  unfold primeOffset
  linear_combination b * offset_eq hp he

theorem preimage (hp : 0 < p) (he : (p:ZMod a) = 1)
    (hI : maps a b N I) (hc : covers a b p I J) {n u : ℕ} (hn : n ∈ I)
    (hu : lin a b n = p*u) :
    ∃ x ∈ J, lin a b x = u ∧ primeArg a b p x = n := by
  let x : ℤ := n - (((p-1)/a:ℕ):ℤ)*u
  have h₁ : (a:ℤ)*n+b = p*(u:ℤ) := by
    rw [← lin_pos_eq (mem_Ioc.mp (hI n hn)).1,hu,Nat.cast_mul]
  have h₂ : (a:ℤ)*x+b = u := by
    unfold x
    linear_combination h₁ - (u:ℤ) * offset_eq hp he
  have h₃ : p*x + primeOffset a b p = n := by
    unfold x primeOffset
    linear_combination -(n:ℤ) * offset_eq hp he + ((((p-1)/a:ℕ):ℤ)) * h₁
  obtain ⟨hx,hj⟩ := hc n hn x h₃
  exact ⟨x.toNat,hj,by simp only [lin,Int.toNat_of_nonneg hx,h₂,Int.toNat_natCast],
    by simp only [primeArg,lin,Int.toNat_of_nonneg hx,h₃,Int.toNat_natCast]⟩

theorem transport_arg (ha : 0 < a) (hp : 0 < p) (he : (p:ZMod a) = 1)
    (hI : maps a b N I) (hJ : maps a b N J) (hc : covers a b p I J)
    (hg : ∀ n, n ∉ I → g n = 0) {x : ℕ} (hx : x ∈ J) :
    transport a b I g (p * lin a b x) = g (primeArg a b p x) := by
  rw [transport]
  split
  next h =>
    obtain ⟨z,hz,he',hn⟩ := preimage hp he hI hc h.choose_spec.1 h.choose_spec.2
    have e := lin_strict_on ha (mem_Ioc.mp (hJ z hz)).1 he'
    exact congrArg g (hn.symm.trans (congrArg (primeArg a b p) e))
  next h =>
    symm
    refine hg _ fun hn => h ⟨_,hn,?_⟩
    have hpos := (mem_Ioc.mp (hI _ hn)).1
    have h' := (mem_Ioc.mp (hJ _ hx)).1
    have h'' := arg_eq (b:=b) hp he (x:ℤ)
    have hn' : 0 ≤ (p:ℤ)*x+primeOffset a b p := by
      by_contra! hz
      have hzero : primeArg a b p x = 0 := Int.toNat_of_nonpos hz.le
      rw [hzero] at hn
      have hb : 0 < b := by simpa [lin] using (mem_Ioc.mp (hI 0 hn)).1
      have hh : 0 ≤ primeOffset a b p := mul_nonneg (by positivity) hb.le
      exact hz.not_ge (add_nonneg (by positivity) hh)
    apply Int.ofNat_inj.mp
    rw [lin_pos_eq hpos,Nat.cast_mul,lin_pos_eq h']
    simpa only [primeArg,lin,Int.toNat_of_nonneg hn'] using h''

theorem pair_sum (ha : 0 < a) (hI : maps a b N I) (hJ : maps a b N J)
    (hp : 0 < p) (he : (p:ZMod a) = 1) (hc : covers a b p I J)
    (hq : 0 < q) (hf : (q:ZMod a) = 1) (hd : covers a b q I J)
    (hg : ∀ n, n ∉ I → g n = 0) :
    primePair N (transport a b I g) p q = ∑ x ∈ J, doubleRow a b p q g x := by
  symm
  refine sum_of_injOn (lin a b) (fun i hi _ _ e => lin_strict_on ha
    (mem_Ioc.mp (hJ i hi)).1 e) (fun i hi => hJ i hi) ?_ ?_
  · intro u _ hu
    have h : ¬ ∃ n ∈ I, lin a b n = p*u := by
      rintro ⟨n,hn,e⟩
      obtain ⟨x,hx,hx',_⟩ := preimage hp he hI hc hn e
      exact hu ⟨x,hx,hx'⟩
    rw [transport,dite_eq_right h,zero_mul]
  · intro n hn
    rw [transport_arg ha hp he hI hJ hc hg hn,transport_arg ha hq hf hI hJ hd hg hn]
    rfl

end Katai

end
end AffineElliott
end
