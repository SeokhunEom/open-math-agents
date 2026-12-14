import SigmaQuarticListAll
import SigmaRationalReturnAll

/-! Decouple the input saving from the length exponent. The exceptional set is fixed before the quintic, the run length, and the avoiding inputs. -/

namespace SigmaUniformMarks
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
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaStateList (initial initial_mem Mark Candidates Signed)
open SigmaQuarticList (Eligible family Captures to_signed)
open SigmaTurning (View Model)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}
variable {A : ℂ[X]} {w₂ : ℂ}
variable {X₀ : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {J₀ : Finset ℤ}
variable {E₀ : Finset (ℕ × ℕ)}
variable {V₀ : Finset ℚ[X]}

def Saving (N k h : ℕ) (D : Finset (ℕ × ℕ)) :=
  ∀ K,N≤ K^k → ∀ P : ℚ[X],P.natDegree=5 → ∀ S : Finset ℕ,
    Candidates N K D P S → S.card^(19*h)≤ N^(19*h-1)

theorem saving (k h : ℕ) (g : 0< k) (m : 68≤ h) :
    ∀ᶠ N : ℕ in atTop,∃ D : Finset (ℕ × ℕ),D.card^h≤ N^327 ∧ Saving N k h D := by
  have p : 0< h := by omega
  obtain ⟨B,r⟩ := eventually_atTop.mp (SigmaRationalReturn.shorter k g)
  filter_upwards [SigmaStateList.dense (19*h) (by omega),SigmaContinuation.continuation 5 2 h p,
    SigmaPrefixList.entry_bound h p,eventually_ge_atTop ((2^h)^19),
    eventually_ge_atTop (2^h),eventually_ge_atTop 23,eventually_ge_atTop (B^h)] with N y x z s b n l
  have j : 2≤ budget h N := (Nat.le_nthRoot_iff p.ne').mpr b
  have v := SigmaShortStart.max_pow p N
  have o := (Nat.le_self_pow p.ne' _).trans v
  have a := r (budget h N) ((Nat.le_nthRoot_iff p.ne').mpr l)
  obtain ⟨D,c,u⟩ := SigmaRationalReturn.hit n j o a z
  refine ⟨D,SigmaShortStart.cost p c,?_⟩
  intro K e P d S i
  by_contra! t
  obtain ⟨R,L,T,w,y₀,f,b₀,l₀⟩ := y K D P d S i t
  have h₀ : Meets N (budget h N) K D := u K (o.trans e)
  have q := SigmaStateLift.natural p n (SigmaShortStart.fits p s y₀ f) h₀ w x l₀
  exact b₀.not_ge ((Nat.pow_le_pow_left q 2).trans (SigmaStateList.tiny m j v))

#print axioms saving
end
end SigmaUniformMarks

/-! For one marked quintic, adjoin the initial pairs of all avoiding runs to the common exceptional set. -/

namespace SigmaUniformMarks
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
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaStateList (initial initial_mem Mark Candidates Signed)
open SigmaQuarticList (Eligible family Captures to_signed)
open SigmaTurning (View Model)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}
variable {A : ℂ[X]} {w₂ : ℂ}
variable {X₀ : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {J₀ : Finset ℤ}
variable {E₀ : Finset (ℕ × ℕ)}
variable {V₀ : Finset ℚ[X]}

lemma per_state (v : Saving N k h D₀) (h₀ : N≤ K^k) (d : P.natDegree=5) :
    (initial N K D₀ P).card^(19*h)≤ N^(19*h-1) := by
  apply (Nat.pow_le_pow_left card_image_le _).trans
  apply v K h₀ P d
  intro t e
  obtain ⟨a,b⟩ := mem_filter.mp e
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a),b⟩

lemma reserve (n : 0< N) (l : d< h) (p : h≤ m) (a : D₀.card^h≤ N^d) :
    D₀.card^m≤N^(m-1) :=
  SigmaPrefixList.relax n p
    (a.trans (Nat.pow_le_pow_right n (by omega : d≤ h-1))) (by omega)

theorem single (k h : ℕ) (p : 0< k) (g : 328≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K,N≤ K^k →
      ∀ P : ℚ[X],P.natDegree=5 → Eligible N K (2*(19*h)) P := by
  filter_upwards [saving k h p (by omega),eventually_ge_atTop (2^(2*(19*h))),
    eventually_ge_atTop 1] with N a l n
  intro K y P d
  obtain ⟨D,c,v⟩ := a
  have b := reserve n (by omega : 327< h) (by omega : h≤ 19*h) c
  refine ⟨_,SigmaPrefixList.double b (per_state v y d) (by omega) l,?_⟩
  rintro Q₀ A₀ w ⟨t,m,e⟩
  have r : Run N (K+2) Q₀ A₀ :=
    ⟨fun i o => w.row i (by omega),fun i o => w.step i (by omega)⟩
  by_cases u : Avoids (K+2) Q₀ A₀ D
  · exact ⟨0,Nat.zero_le _,mem_union_right _ (initial_mem r m e u)⟩
  unfold Avoids at u
  push Not at u
  obtain ⟨i,_,j,x⟩ := u
  exact ⟨i,j,mem_union_left _ x⟩

#print axioms reserve
#print axioms per_state
#print axioms single
end
end SigmaUniformMarks

/-! A list shared by all marked quartic and quintic states, for any fixed positive length exponent. -/

namespace SigmaUniformMarks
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
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaStateList (initial initial_mem Mark Candidates Signed)
open SigmaQuarticList (Eligible family Captures to_signed)
open SigmaTurning (View Model)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}
variable {A : ℂ[X]} {w₂ : ℂ}
variable {X₀ : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop}
variable {J₀ : Finset ℤ}
variable {E₀ : Finset (ℕ × ℕ)}
variable {V₀ : Finset ℚ[X]}

theorem mixed_pairs (k h : ℕ) (p : 0< k) (g₀ : 328≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K,N≤ K^k →
      ∀ W : Finset ℚ[X],W.card^(2*(2*(19*h)))≤ N →
        (∀ P∈W,P.natDegree=4 ∨ P.natDegree=5) →
        ∃ J : Finset (ℕ × ℕ),J.card^(2*(2*(19*h)))≤ N^(2*(2*(19*h))-1) ∧ Captures N K W J := by
  filter_upwards [SigmaQuarticList.single k p,single k h p g₀,eventually_ge_atTop 1] with N y z n
  intro K l W m v
  refine family (by omega) m ?_
  intro P j
  rcases v P j with d|d
  · exact (y K l P d).relax (by omega) (by decide) n
  exact z K l P d

theorem mixed (k h : ℕ) (p : 0< k) (g₀ : 328≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K,N≤ K^k →
      ∀ W : Finset ℚ[X],W.card^(2*(2*(19*h)))≤ N →
        (∀ P∈W,P.natDegree=4 ∨ P.natDegree=5) →
        ∃ E : Finset (ℤ × ℤ),E.card^(2*(2*(19*h)))≤ N^(2*(2*(19*h))-1) ∧ SigmaStateList.Signed N K W E := by
  filter_upwards [mixed_pairs k h p g₀] with N y
  intro K l W m v
  obtain ⟨D,d,u⟩ := y K l W m v
  obtain ⟨E,e,z⟩ := to_signed u
  exact ⟨E,(Nat.pow_le_pow_left e _).trans d,z⟩

theorem graphs (k h : ℕ) (p : 0< k) (g₀ : 328≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K,N≤ K^k →
      ∀ W : Finset Frame,W.card^(2*(2*(19*h)))≤ N → (∀ f∈W,Model f) →
      ∃ E : Finset (ℤ × ℤ),E.card^(2*(2*(19*h)))≤ N^(2*(2*(19*h))-1) ∧
      ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ j,j+(K+3)≤ H →
        View W (Q₀ j) (A₀ j) →
        ∃ i,j≤ i ∧ i< j+(K+3) ∧ ((Q₀ (i+1):ℤ)-Q₀ i,(A₀ (i+1):ℤ)-A₀ i)∈E := by
  filter_upwards [mixed k h p g₀] with N x
  intro K m W b h
  have g : ∀ P∈W.image start,P.natDegree=4 ∨ P.natDegree=5 := by
    intro P r
    obtain ⟨f,u,rfl⟩ := mem_image.mp r
    rw [(h f u).start_degree]
    exact (h f u).positive.2.2
  obtain ⟨D,y,z⟩ := x K m _ ((Nat.pow_le_pow_left card_image_le _).trans b) g
  refine ⟨D,y,?_⟩
  rintro H Q₀ A₀ w j l ⟨f,r,t,v⟩
  exact z H Q₀ A₀ w j l ⟨_,mem_image_of_mem start r,t,
    SigmaStateList.parameter (h f r) v (w.row j (by omega)),by rw [start,eval_mul,eval_pow,v.1,v.2]⟩

#print axioms mixed_pairs
#print axioms mixed
#print axioms graphs
end
end SigmaUniformMarks
