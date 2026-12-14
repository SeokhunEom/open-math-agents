import SigmaUniformMarksAll

/-! Count every marked position, including the final short tail. The pair at the hit and the distance to it determine the position. -/

namespace SigmaVisitCounts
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

def Finds (N K : ℕ) (C₀ : ℕ → ℕ → Prop) (D : Finset (ℕ × ℕ)) :=
  ∀ Q₀ A₀,Run N K Q₀ A₀ → C₀ (Q₀ 0) (A₀ 0) → ∃ i< K,(Q₀ i,A₀ i)∈D

theorem charge_hits (w : Run N H Q₀ A₀)
    (s : ∀ i∈S,i≤ H ∧ (i+K≤ H → ∃ j< K,(Q₀ (i+j),A₀ (i+j))∈D₀)) :
    S.card≤(D₀.card+1)*K := by
  let J := insert (Q₀ H,A₀ H) D₀
  have x (i) (v : i∈S) : ∃ j,i≤ j ∧ j≤ H ∧ j< i+K ∧ (Q₀ j,A₀ j)∈J := by
    by_cases b : i+K≤ H
    · obtain ⟨j,r,m⟩ := (s i v).2 b
      exact ⟨i+j,by omega,by omega,by omega,mem_insert_of_mem m⟩
    exact ⟨H,(s i v).1,le_rfl,by omega,mem_insert_self _ _⟩
  choose! u p q r c using x
  apply le_trans _ (Nat.mul_le_mul_right K (card_insert_le (Q₀ H,A₀ H) D₀))
  rw [←card_range K,←card_product]
  apply card_le_card_of_injOn (fun i => ((Q₀ (u i),A₀ (u i)),u i-i))
  · intro i a
    exact mem_product.mpr ⟨c i a,mem_range.mpr (show u i-i< K by have := r i a;have := p i a;omega)⟩
  intro i a j b h
  have k := w.fresh (q _ a) (q _ b) (congrArg Prod.fst h)
  have l : u i-i=u j-j := congrArg Prod.snd h
  have := p i a
  have := p j b
  omega

theorem count {C₀ : ℕ → ℕ → Prop} (e : Finds N K C₀ D₀)
    (w : Run N H Q₀ A₀) (s : ∀ i∈S,i≤ H ∧ C₀ (Q₀ i) (A₀ i)) :
    S.card≤(D₀.card+1)*K :=
  charge_hits w fun i v => ⟨(s i v).1,fun b => e _ _ (w.part b) (s i v).2⟩

#print axioms charge_hits
#print axioms count
end
end SigmaVisitCounts

/-! Choose a short block compared to the saving. The loss of charging all positions to their hits leaves half of the original exponent gap. -/

namespace SigmaVisitCounts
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

def span (d N : ℕ) := budget (4*d) N+1

lemma long (p : 0< d) (N : ℕ) : N≤(span d N)^(4*d) :=
  (Nat.lt_pow_nthRoot_add_one (by omega : 4*d≠0) N).le

lemma charge (p : 0< d) (y : (2*(n+2))^(4*d)≤ N) (c : a^d≤ N^(d-1))
    (b : m≤(a+1)*(span d N+n)) : m^(2*d)≤ N^(2*d-1) := by
  have l : 0< N := (show 0<(2*(n+2))^(4*d) by positivity).trans_le y
  have g : 0<4*d := by omega
  let R := budget (4*d) N
  have v : 1≤ R := (Nat.le_nthRoot_iff g.ne').mpr (by rw [one_pow];exact l)
  have u : span d N+n≤(n+2)*R := by
    change R+1+n≤_
    rw [add_mul,two_mul]
    have h := Nat.le_mul_of_pos_right n v
    omega
  have r : (max a 1)^d≤ N^(d-1) := by
    rcases le_total a 1 with t|t
    · rw [max_eq_right t,one_pow]
      exact Nat.one_le_pow _ _ l
    rwa [max_eq_left t]
  have h : m≤2*(n+2)*R*max a 1 := by
    apply b.trans
    apply (Nat.mul_le_mul (show a+1≤2*max a 1 by omega) u).trans_eq
    ring
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,←pow_mul,show 2*d*2=4*d by omega]
  apply (Nat.pow_le_pow_left h _).trans
  rw [mul_pow,mul_pow,show (max a 1)^(4*d)=((max a 1)^d)^4 by rw [mul_comm 4,pow_mul]]
  apply (Nat.mul_le_mul (Nat.mul_le_mul y (SigmaShortStart.max_pow g N))
    (Nat.pow_le_pow_left r 4)).trans_eq
  rw [←pow_mul,←sq,←pow_add,show 2+(d-1)*4=(2*d-1)*2 by omega]

#print axioms long
#print axioms charge
end
end SigmaVisitCounts

/-! The saving on the total number of visits holds irrespective of the number of transitions, even when the run is shorter than a block. -/

namespace SigmaVisitCounts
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

lemma detects (e : Captures N K V₀ D₀) : Finds N (K+3) (Mark N V₀) D₀ := by
  intro Q₀ A₀ w v
  obtain ⟨i,j,l⟩ := e Q₀ A₀ w v
  exact ⟨i,by omega,l⟩

lemma graph (v : View W q a) (r : Row N q a) (m : ∀ f∈W,Model f) :
    Mark N (W.image start) q a := by
  obtain ⟨f,l,t,e⟩ := v
  exact ⟨_,mem_image_of_mem start l,t,SigmaStateList.parameter (m f l) e r,
    by rw [start,eval_mul,eval_pow,e.1,e.2]⟩

theorem marks (h : ℕ) (g : 328≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ V : Finset ℚ[X],V.card^(76*h)≤ N →
      (∀ P∈V,P.natDegree=4 ∨ P.natDegree=5) →
      ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ S : Finset ℕ,
      (∀ i∈S,i≤ H ∧ Mark N V (Q₀ i) (A₀ i)) →
      S.card^(2*(76*h))≤ N^(2*(76*h)-1) := by
  have p : 0<76*h := by omega
  filter_upwards [SigmaUniformMarks.mixed_pairs (4*(76*h)) h (by omega) g,
    eventually_ge_atTop ((2*(3+2))^(4*(76*h)))] with N a n
  rw [show 2*(2*(19*h))=76*h by omega] at a
  intro V c v H Q₀ A₀ w S y
  obtain ⟨J,d,j⟩ := a _ (long p N) V c v
  exact charge p (n:=3) n d (count (detects j) w y)

theorem graphs (h : ℕ) (g : 328≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ W : Finset Frame,W.card^(76*h)≤ N → (∀ f∈W,Model f) →
      ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ S : Finset ℕ,
      (∀ i∈S,i≤ H ∧ View W (Q₀ i) (A₀ i)) →
      S.card^(2*(76*h))≤ N^(2*(76*h)-1) := by
  filter_upwards [marks h g] with N x
  intro W b v H Q₀ A₀ w S y
  have k : ∀ P∈W.image start,P.natDegree=4 ∨ P.natDegree=5 := by
    intro P r
    obtain ⟨f,u,rfl⟩ := mem_image.mp r
    rw [(v f u).start_degree]
    exact (v f u).positive.2.2
  exact x _ ((Nat.pow_le_pow_left card_image_le _).trans b) k _ _ _ w S
    (fun i a => ⟨(y i a).1,graph (y i a).2 (w.row i (y i a).1) v⟩)

#print axioms detects
#print axioms graph
#print axioms marks
#print axioms graphs
end
end SigmaVisitCounts
