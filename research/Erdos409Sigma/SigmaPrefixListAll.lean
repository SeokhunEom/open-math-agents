import SigmaShortStartAll
import SigmaContinuationAll

/-! The one-step input bound follows from the uniform continuation theorem, applied in the first positive window only. -/

namespace SigmaPrefixList
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaShortStart (Follows Matches Avoids Starts budget)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

theorem entry_bound (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,EntryBound N (budget k N) := by
  filter_upwards [SigmaContinuation.entry 5 k p] with N y
  intro P w
  obtain ⟨D,E,c,h,_,l⟩ := y P w.le
  have b : (E ∩ Icc 1 N).card^k≤ N := by
    apply h 0 _ (inter_subset_left)
    intro t m
    have x := mem_Icc.mp (mem_inter.mp m).2
    omega
  refine ⟨D,E ∩ Icc 1 N,(Nat.le_nthRoot_iff p.ne').mpr c,
    (Nat.le_nthRoot_iff p.ne').mpr b,?_⟩
  intro t t₀ t₁ i q a r e
  have o : t∉E := fun u => i (mem_inter.mpr ⟨u,mem_Icc.mpr ⟨t₀,t₁⟩⟩)
  exact l t (t₁.trans (Nat.le_self_pow (by decide) _)) o q a
    ⟨r.primeQ,r.primeA,r.lowQ,e,r.size⟩

theorem starts (k : ℕ) (p : 68≤ k) : ∀ᶠ N : ℕ in atTop,Starts k N := by
  filter_upwards [SigmaShortStart.short k p,entry_bound k (by omega)] with _ a b
  exact a b

#print axioms entry_bound
#print axioms starts
end
end SigmaPrefixList

/-! Absorb the common exceptional set into a single power-saving list. The elementary estimate is also useful for successive unions. -/

namespace SigmaPrefixList
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaShortStart (Follows Matches Avoids Starts budget)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

lemma relax (p : 0< N) (b : m≤ k) (e : n^m≤ N^(m-1)) (l : 0< m) :
    n^k≤ N^(k-1) := by
  have u : n≤ N := (Nat.pow_le_pow_iff_left l.ne').mp
    (e.trans (Nat.pow_le_pow_right p (Nat.sub_le _ _)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [pow_add,show m+d-1=m-1+d by omega,pow_add]
  exact Nat.mul_le_mul e (Nat.pow_le_pow_left u d)

lemma double {ι : Type*} [DecidableEq ι] {D E : Finset ι} (a : D.card^m≤ N^(m-1))
    (b : E.card^m≤ N^(m-1)) (p : 0< m) (g : 2^(2*m)≤ N) :
    (D∪E).card^(2*m)≤ N^(2*m-1) := by
  have y : (D∪E).card≤2*max D.card E.card := (card_union_le _ _).trans (by omega)
  have u : (max D.card E.card)^m≤ N^(m-1) := by
    rcases le_total D.card E.card with l|l
    · rwa [max_eq_right l]
    rwa [max_eq_left l]
  apply (Nat.pow_le_pow_left y _).trans
  rw [mul_pow,mul_comm 2 m,pow_mul (max _ _)]
  rw [mul_comm 2 m] at g
  apply (Nat.mul_le_mul g (Nat.pow_le_pow_left u 2)).trans
  rw [←pow_mul,←pow_succ',show (m-1)*2+1=m*2-1 by omega]

set_option exponentiation.threshold 512 in
lemma unite (p : 328≤ k) (g : 2^(76*k)≤ N) (D E : Finset (ℕ × ℕ))
    (b : D.card^k≤ N^327) (l : E.card^(38*k)≤ N^(38*k-1)) :
    (D∪E).card^(76*k)≤ N^(76*k-1) := by
  have n : 0< N := lt_of_lt_of_le (by positivity) g
  rw [show 76*k=2*(38*k) by ring] at g ⊢
  exact double (relax n (by omega : k≤38*k)
    (b.trans (Nat.pow_le_pow_right n (by omega : 327≤ k-1))) (by omega)) l (by omega) g

#print axioms relax
#print axioms double
#print axioms unite
end
end SigmaPrefixList

/-! A common list of exact pairs suffices for all runs whose first three rows follow one of the listed quintic prefixes. All later rows may be arbitrary. -/

namespace SigmaPrefixList
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaShortStart (Follows Matches Avoids Starts budget)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

def Covers (N K : ℕ) (W : Finset (ℕ → Frame)) (J : Finset (ℕ × ℕ)) :=
  ∀ Q₀ A₀,Run N (K+2) Q₀ A₀ → Follows N W Q₀ A₀ →
    ∃ i≤ K+2,(Q₀ i,A₀ i)∈J

theorem pairs (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset (ℕ → Frame),W.card^(38*k)≤ N → (∀ Z∈W,Family 5 2 Z) →
      ∃ J : Finset (ℕ × ℕ),J.card^(76*k)≤ N^(76*k-1) ∧ Covers N K W J := by
  filter_upwards [starts k (by omega),eventually_ge_atTop (2^(76*k))] with N g l
  intro K y W b v
  obtain ⟨D,E,m,z,e⟩ := SigmaShortStart.collect g (by omega) y W b v
  refine ⟨D∪E,unite p l D E m z,?_⟩
  intro Q₀ A₀ w h
  by_cases a : Avoids (K+2) Q₀ A₀ D
  · exact ⟨0,Nat.zero_le _,mem_union_right _ (e Q₀ A₀ w h a)⟩
  unfold Avoids at a
  push Not at a
  obtain ⟨i,_,c,r⟩ := a
  exact ⟨i,c,mem_union_left _ r⟩

lemma slice (w : Run N H Q₀ A₀) (e : i+K≤ H) :
    Run N K (fun j => Q₀ (i+j)) (fun j => A₀ (i+j)) := by
  refine ⟨fun j h => w.row (i+j) (by omega),?_⟩
  intro j h
  exact w.step (i+j) (by omega)

#print axioms pairs
#print axioms slice
end
end SigmaPrefixList

/-! One extra transition sends the pair list to a list of signed differences, valid at every starting position of every longer run. -/

namespace SigmaPrefixList
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaShortStart (Follows Matches Avoids Starts budget)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

def Signed (N K : ℕ) (W : Finset (ℕ → Frame)) (E : Finset (ℤ × ℤ)) :=
  ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ j,j+(K+3)≤ H →
    Follows N W (fun i => Q₀ (j+i)) (fun i => A₀ (j+i)) →
      ∃ i,j≤ i ∧ i< j+(K+3) ∧ ((Q₀ (i+1):ℤ)-Q₀ i,(A₀ (i+1):ℤ)-A₀ i)∈E

theorem signed (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset (ℕ → Frame),W.card^(38*k)≤ N → (∀ Z∈W,Family 5 2 Z) →
      ∃ E : Finset (ℤ × ℤ),E.card^(76*k)≤ N^(76*k-1) ∧ Signed N K W E := by
  filter_upwards [pairs k p] with N y
  intro K l W m v
  obtain ⟨D,d,u⟩ := y K l W m v
  obtain ⟨E,e,z⟩ := SigmaAtlas.exceptional D
  refine ⟨E,(Nat.pow_le_pow_left e _).trans d,?_⟩
  intro H Q₀ A₀ w j b f
  obtain ⟨i,h,q⟩ := u _ _ (slice w (i:=j) (by omega)) f
  have g : j+i< H := by omega
  have r := w.row _ g
  exact ⟨j+i,by omega,by omega,z _ _ _ _ q r.primeQ r.primeA (w.step _ g)⟩

#print axioms signed
end
end SigmaPrefixList
