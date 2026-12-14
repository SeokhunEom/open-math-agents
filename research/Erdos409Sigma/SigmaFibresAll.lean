import SigmaPlaneVisitsAll

/-! Specialize in the smaller coordinate. Except when the full axis is contained in the curve, each fixed value allows only a bounded number of pairs. -/

namespace SigmaFibres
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
open SigmaPlaneVisits (Event Covers)
open SigmaAtlas (ZeroAt)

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
variable {Y₀ : Polynomial (ℤ[X])}

def rowQ (Y : Polynomial (ℤ[X])) (q : ℕ) := Y.map (evalRingHom (q:ℤ))
def rowA (Y : Polynomial (ℤ[X])) (a : ℕ) := Y.eval (C (a:ℤ))

lemma left (h : Bidegree n Y₀) (q : ℕ) : (rowQ Y₀ q).natDegree≤ n :=
  natDegree_map_le.trans h.2.1.le

lemma right (h : Bidegree n Y₀) (a : ℕ) : (rowA Y₀ a).natDegree≤ n := by
  rw [rowA,eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [←map_pow]
  exact (natDegree_mul_C_le _ _).trans (h.2.2 i).le

def pairs (Y : Polynomial (ℤ[X])) (v : ℕ) :=
  ((rowQ Y v).roots.toFinset.image (fun b : ℤ => (v,b.toNat))) ∪
    ((rowA Y v).roots.toFinset.image (fun b : ℤ => (b.toNat,v)))

def Proper (Y : Polynomial (ℤ[X])) (q a : ℕ) :=
  ZeroAt Y q a ∧ (q≤ a → rowQ Y q≠0) ∧ (a< q → rowA Y a≠0)

lemma pairs_card (h : Bidegree n Y₀) (v : ℕ) : (pairs Y₀ v).card≤2*n := by
  rw [two_mul]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (left h v)))
  exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (right h v)))

lemma pairs_mem (u : Proper Y₀ q a) : (q,a)∈pairs Y₀ (min q a) := by
  rcases le_or_gt q a with r|r
  · rw [min_eq_left r]
    apply mem_union_left
    refine mem_image.mpr ⟨(a:ℤ),Multiset.mem_toFinset.mpr ((mem_roots (u.2.1 r)).mpr ?_),by simp⟩
    rw [IsRoot,rowQ,map_evalRingHom_eval]
    exact u.1
  rw [min_eq_right r.le]
  apply mem_union_right
  exact mem_image.mpr ⟨(q:ℤ),Multiset.mem_toFinset.mpr ((mem_roots (u.2.2 r)).mpr u.1),by simp⟩

#print axioms left
#print axioms right
#print axioms pairs_card
#print axioms pairs_mem
end
end SigmaFibres

/-! Bound visits with a prescribed exceptional minimum by enumerating specialized roots for all equations. -/

namespace SigmaFibres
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
open SigmaPlaneVisits (Event Covers)
open SigmaAtlas (ZeroAt)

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
variable {Y₀ : Polynomial (ℤ[X])}

def special (D : Finset (Polynomial (ℤ[X]))) (V : Finset ℕ) :=
  D.biUnion (fun Y => V.biUnion (pairs Y))

lemma special_le (d : ∀ Y∈D₁,Bidegree n Y) (v : V.card≤ D₁.card*(2*n)) :
    (special D₁ V).card≤ D₁.card^2*(2*n)^2 := by
  apply (card_biUnion_le_card_mul D₁ _ (V.card*(2*n))
    (fun Y j => card_biUnion_le_card_mul _ _ _ (fun i _ => pairs_card (d Y j) i))).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v)).trans_eq
  ring

def ProperAt (D : Finset (Polynomial (ℤ[X]))) (q a : ℕ) := ∃ Y∈D,Proper Y q a

lemma special_mem (e : ProperAt D₁ q a) (v : min q a∈V) : (q,a)∈special D₁ V := by
  obtain ⟨Y,j,p⟩ := e
  exact mem_biUnion.mpr ⟨Y,j,mem_biUnion.mpr ⟨_,v,pairs_mem p⟩⟩

lemma rare (d : ∀ Y∈D₁,Bidegree n Y) (v : V.card≤ D₁.card*(2*n))
    (w : Run N H Q₀ A₀) (s : ∀ i∈S,i≤ H ∧ ProperAt D₁ (Q₀ i) (A₀ i) ∧
      min (Q₀ i) (A₀ i)∈V) : S.card≤ D₁.card^2*(2*n)^2 := by
  apply le_trans _ (special_le d v)
  apply card_le_card_of_injOn (fun i => (Q₀ i,A₀ i))
  · intro i a
    exact special_mem (s _ a).2.1 (s _ a).2.2
  exact fun i a j b => w.fresh (s i a).1 (s j b).1

lemma cost (a : 4≤ d) (g : 0< N) (k : D₁.card^d≤ N) (r : (2*n)^(2*d)≤ N)
    (l : S.card≤ D₁.card^2*(2*n)^2) : S.card^d≤ N^(d-1) := by
  apply (Nat.pow_le_pow_left l d).trans
  rw [mul_pow,←pow_mul (2*n),←pow_mul D₁.card,mul_comm 2 d,pow_mul D₁.card]
  rw [mul_comm 2 d] at r
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left k 2) r).trans
  rw [←pow_succ]
  exact Nat.pow_le_pow_right g (by omega)

#print axioms special_le
#print axioms special_mem
#print axioms rare
#print axioms cost
end
end SigmaFibres

/-! Count single visits without line components at the minimum, together with triple visits even when there are line components. -/

namespace SigmaFibres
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
open SigmaPlaneVisits (Event Covers)
open SigmaAtlas (ZeroAt)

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
variable {Y₀ : Polynomial (ℤ[X])}

def Occurs (D : Finset (Polynomial (ℤ[X]))) (Q A : ℕ → ℕ) (i : ℕ) :=
  ProperAt D (Q i) (A i) ∨
    (Residues (fun j => Q (i+j)) ∧ ∀ j≤2,OnAny D (Q (i+j)) (A (i+j)))

theorem bound (n h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset (Polynomial (ℤ[X])),D.card^(912*h)≤ N → (∀ Y∈D,Bidegree n Y) →
    ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ S : Finset ℕ,
      (∀ i∈S,i≤ H ∧ Occurs D Q₀ A₀ i) →
        S.card^(2*(912*h))≤ N^(2*(912*h)-1) := by
  filter_upwards [SigmaPlaneVisits.visits n h g,eventually_ge_atTop ((2*n)^(2*(912*h))),
    eventually_ge_atTop (2^(2*(912*h))),eventually_ge_atTop 1] with N x y z b
  intro D c d H Q₀ A₀ w S s
  obtain ⟨V,v,r⟩ := x D c d
  let T := S.filter (fun i => ProperAt D (Q₀ i) (A₀ i) ∧ min (Q₀ i) (A₀ i)∈V)
  have e := rare (S:=T) d v w
    (fun i m => ⟨(s _ (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩)
  have a := cost (by omega) b c y e
  have f : (S\T).card^(912*h)≤ N^(912*h-1) := by
    apply r H Q₀ A₀ w
    intro i j
    obtain ⟨m,l⟩ := mem_sdiff.mp j
    refine ⟨(s i m).1,?_⟩
    rcases (s i m).2 with k|k
    · left
      simp only [Nat.add_zero]
      refine ⟨?_,fun o => l (mem_filter.mpr ⟨m,k,o⟩)⟩
      obtain ⟨Y,u,p⟩ := k
      exact ⟨Y,u,p.1⟩
    exact .inr k
  have k := SigmaPrefixList.double f a (by omega) z
  rwa [sdiff_union_of_subset (show T⊆S from filter_subset _ _)] at k

#print axioms bound
end
end SigmaFibres
