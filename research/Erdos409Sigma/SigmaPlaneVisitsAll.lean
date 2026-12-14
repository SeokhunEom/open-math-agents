import SigmaVisitCountsAll
import SigmaRigidPathsAll

/-! A short rigid path gives a single state mark in a family no larger than the list of possible paths. -/

namespace SigmaPlaneVisits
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
open SigmaRigidPaths (Seen Single Three OnAny chart arg)
open SigmaVisitCounts (span long charge count charge_hits)
open SigmaAtlas (Bidegree Residues)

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
variable {D₁ : Finset (Polynomial (ℤ[X]))} {L₁₀ : Finset (ℕ → Frame)}

def states (A : Finset (ℕ → Frame)) :=
  (A.image (fun Z => start (Z 0))).filter (fun P => P.natDegree=4 ∨ P.natDegree=5)

lemma card (A : Finset (ℕ → Frame)) : (states A).card≤ A.card :=
  (card_filter_le _ _).trans card_image_le

lemma degree (h : P∈states L₁₀) : P.natDegree=4 ∨ P.natDegree=5 :=
  (mem_filter.mp h).2

lemma parameter (s : Row N q a) : min q a≤ N^6 := by
  have l : q≤ a*q^2 := (Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans
    (Nat.le_mul_of_pos_left _ s.primeA.pos)
  have n := s.size.trans (Nat.pow_le_pow_right (by
    by_contra! y
    have v := s.primeQ.pos
    have r := s.size
    rw [show N=0 by omega,show (0:ℕ)^5=0 by decide] at r
    omega : 0< N) (by decide : 5≤6))
  omega

lemma mark (e : Seen N K L₁₀ Q₀ A₀) :
    Mark N (states L₁₀) (Q₀ 0) (A₀ 0) := by
  obtain ⟨Z,r,u⟩ := e
  have p := u.2.1.nonlinear 0 (Nat.zero_le _)
  have l := u.1.fits 0 (Nat.zero_le _)
  have j : start (Z 0)∈states L₁₀ := by
    unfold states
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨Z,r,rfl⟩,?_⟩
    unfold SigmaRigidPaths.Nonlinear at p
    rw [SigmaIntegralPaths.degree (by omega) (by omega),total]
    omega
  exact ⟨start (Z 0),j,min (Q₀ 0) (A₀ 0),parameter (u.1.run.row 0 (Nat.zero_le _)),
    by rw [start,eval_mul,eval_pow,l.1,l.2]⟩

#print axioms parameter
#print axioms card
#print axioms degree
#print axioms mark
end
end SigmaPlaneVisits

/-! For a single visit away from the exceptional minima or a triple of visits, either a pair occurs immediately on the short list or a quartic or quintic state is marked. -/

namespace SigmaPlaneVisits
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
open SigmaRigidPaths (Seen Single Three OnAny chart arg)
open SigmaVisitCounts (span long charge count charge_hits)
open SigmaAtlas (Bidegree Residues)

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
variable {D₁ : Finset (Polynomial (ℤ[X]))} {L₁₀ : Finset (ℕ → Frame)}

def Event (D : Finset (Polynomial (ℤ[X]))) (V : Finset ℕ) (Q A : ℕ → ℕ) :=
  (OnAny D (Q 0) (A 0) ∧ min (Q 0) (A 0)∉V) ∨
    (Residues Q ∧ ∀ i≤2,OnAny D (Q i) (A i))

def Covers (N K : ℕ) (D : Finset (Polynomial (ℤ[X]))) (V : Finset ℕ)
    (J : Finset (ℕ × ℕ)) :=
  ∀ Q A,Run N (K+5) Q A → Event D V Q A → ∃ i< K+5,(Q i,A i)∈J

lemma first (v : Single N 3 D₁ V D₀ L₁₀) (u : Three N 3 D₁ D₀ L₁₀)
    (w : Run N (K+5) Q₀ A₀) (h : Event D₁ V Q₀ A₀) :
    ∃ i≤2,(Q₀ i,A₀ i)∈D₀ ∨ Mark N (states L₁₀) (Q₀ i) (A₀ i) := by
  have r (d) (e : d≤ K+5) : Run N d Q₀ A₀ :=
    ⟨fun i b => w.row _ (b.trans e),fun i b => w.step _ (b.trans_le e)⟩
  rcases h with ⟨z,b⟩|⟨c,m⟩
  · refine ⟨0,by decide,?_⟩
    rcases v _ _ (r 3 (by omega)) z with x|x|x
    · exact .inl x
    · exact (b x).elim
    exact .inr (mark x)
  obtain ⟨i,p,x⟩ := u _ _ (r 5 (by omega)) c m
  refine ⟨i,p,?_⟩
  rcases x with y|y
  · exact .inl y
  right
  simpa only [Nat.add_zero] using mark y

theorem cover (v : Single N 3 D₁ V D₀ L₁₀) (u : Three N 3 D₁ D₀ L₁₀)
    (a : Captures N K (states L₁₀) E₀) :
    Covers N K D₁ V (D₀ ∪ E₀) := by
  intro Q A w h
  obtain ⟨i,p,z⟩ := first v u w h
  rcases z with r|r
  · exact ⟨i,by omega,mem_union_left _ r⟩
  have f := w.part (show i+(K+3)≤ K+5 by omega)
  obtain ⟨j,l,q⟩ := a _ _ f r
  exact ⟨i+j,by omega,mem_union_right _ q⟩

#print axioms first
#print axioms cover
end
end SigmaPlaneVisits

/-! One common pair list captures both kinds of visits for a growing family of moving plane curves. The length exponent is independent of the saving. -/

namespace SigmaPlaneVisits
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
open SigmaRigidPaths (Seen Single Three OnAny chart arg)
open SigmaVisitCounts (span long charge count charge_hits)
open SigmaAtlas (Bidegree Residues)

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
variable {D₁ : Finset (Polynomial (ℤ[X]))} {L₁₀ : Finset (ℕ → Frame)}

theorem many (n k h : ℕ) (p : 0< k) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K,N≤ K^k →
    ∀ D : Finset (Polynomial (ℤ[X])),D.card^(912*h)≤ N → (∀ Y∈D,Bidegree n Y) →
    ∃ V : Finset ℕ,∃ J : Finset (ℕ × ℕ),V.card≤ D.card*(2*n) ∧
      J.card^(456*h)≤ N^(456*h-1) ∧ Covers N K D V J := by
  filter_upwards [SigmaUniformMarks.mixed_pairs k (3*h) p (by omega),
    SigmaRigidPaths.family 3 (76*h) n (by decide) (by omega),
    eventually_ge_atTop (2^(456*h)),eventually_ge_atTop 1] with N x y l b
  rw [show 2*(2*(19*(3*h)))=228*h by omega] at x
  rw [show 12*(76*h)=912*h by omega,show 3*(76*h)=228*h by omega] at y
  intro K t D c d
  obtain ⟨V,J,A,v,w,r,s,u⟩ := y D c d
  obtain ⟨E,a,m⟩ := x K t (states A)
    ((Nat.pow_le_pow_left (card A) _).trans r) (fun _ j => degree j)
  refine ⟨V,J∪E,v,?_,cover s u m⟩
  have o := SigmaPrefixList.relax b (by omega : 48≤228*h) w (by decide)
  rw [show 456*h=2*(228*h) by omega] at l ⊢
  exact SigmaPrefixList.double o a (by omega) l

theorem visits (n h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset (Polynomial (ℤ[X])),D.card^(912*h)≤ N → (∀ Y∈D,Bidegree n Y) →
    ∃ V : Finset ℕ,V.card≤ D.card*(2*n) ∧
    ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ S : Finset ℕ,
      (∀ i∈S,i≤ H ∧ Event D V (fun j => Q₀ (i+j)) (fun j => A₀ (i+j))) →
        S.card^(912*h)≤ N^(912*h-1) := by
  have p : 0<456*h := by omega
  filter_upwards [many n (4*(456*h)) h (by omega) g,
    eventually_ge_atTop ((2*(5+2))^(4*(456*h)))] with N x y
  intro D c a
  obtain ⟨V,J,v,w,r⟩ := x _ (long p N) D c a
  refine ⟨V,v,?_⟩
  intro H Q₀ A₀ u S s
  rw [show 912*h=2*(456*h) by omega]
  apply charge p (n:=5) y w
  apply charge_hits u
  intro i j
  exact ⟨(s _ j).1,fun l => r _ _ (u.part l) (s _ j).2⟩

#print axioms many
#print axioms visits
end
end SigmaPlaneVisits
