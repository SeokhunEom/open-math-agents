import SigmaLongPathsAll

/-! Given the state and the linear coordinate, the leading coefficient of the base resolves the only possible sign ambiguity. -/

namespace SigmaLastRows
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}

lemma base_nonzero (h : Good f) : f.1≠0 := by
  apply SigmaTurning.nz_polynomial
  unfold Good at h
  omega

lemma fixed_state (p : Good f) (e : start f=start g) (d : f.1.natDegree=g.1.natDegree)
    (a : axis f=axis g) (l : f.1.leadingCoeff=g.1.leadingCoeff) : f=g := by
  unfold start at e
  by_cases h : f.1.natDegree=1
  · have k : f.1=g.1 := by simpa only [axis,←d,h,ite_true] using a
    rw [←k] at e
    exact Prod.ext k (mul_right_cancel₀ (pow_ne_zero 2 (base_nonzero p)) e)
  have b : f.2=g.2 := by simpa only [axis,←d,h,ite_false] using a
  rw [←b] at e
  have t : f.2≠0 := SigmaTurning.nz_polynomial (by unfold Good at p;omega)
  refine Prod.ext ?_ b
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ t e) with u|u
  · exact u
  have q := leadingCoeff_ne_zero.mpr (base_nonzero p)
  rw [u,leadingCoeff_neg] at l q
  exact (q (by linarith)).elim

lemma parameters (a : code f g r₀=code f' g' r₁) :
    axis f=axis f' ∧ f.1.natDegree=f'.1.natDegree ∧
    f.1.leadingCoeff=f'.1.leadingCoeff ∧
    SigmaLocalShape.side f (SigmaLocalShape.center g.1)=
    SigmaLocalShape.side f' (SigmaLocalShape.center g'.1) := by
  simp only [code,Prod.mk.injEq] at a
  obtain ⟨r,_,_,d,e,_,k⟩ := a
  exact ⟨r,d,e,k⟩

lemma resolve (a : code f g r₀=code f' g' r₁) (p : Good f) (e : start f=start f') : f=f' :=
  fixed_state p e (parameters a).2.1 (parameters a).1 (parameters a).2.2.1

#print axioms base_nonzero
#print axioms fixed_state
#print axioms parameters
#print axioms resolve
end
end SigmaLastRows

/-! Three cyclic orderings of the record suffice to recover the last row. Only the original order is assumed to satisfy the transitions. -/

namespace SigmaLastRows
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}

structure Three (f g r : Frame) : Prop where
  left : Good f
  middle : Good g
  last : Good r
  pair : g.1.natDegree=1 ∨ r.1.natDegree=1
  first : start g=finish f
  second : start r=finish g

abbrev Label := Code × Code × Code

def label (f g r : Frame) : Label := (code f g r,code g r f,code r f g)

theorem last_eq (p : Three f g r₀) (t : Three f' g' r₁)
    (e : label f g r₀=label f' g' r₁) : r₀=r₁ := by
  simp only [label,Prod.mk.injEq] at e
  obtain ⟨a,b,c⟩ := e
  obtain ⟨k,d,l,s⟩ := parameters b
  have u : g=g' := by
    by_cases h : g.1.natDegree=1
    · have j := h
      rw [d] at j
      have y := SigmaLocalShape.decode
        ⟨p.left,h,p.last,p.first,p.second⟩ ⟨t.left,j,t.last,t.first,t.second⟩ a
      exact resolve b p.middle (by rw [p.first,t.first,y])
    have z := p.pair.resolve_left h
    have x : g.2=g'.2 := by simpa only [axis,←d,h,ite_false] using k
    have w := (parameters c).2.1
    have y : r₀.1=r₁.1 := by simpa only [axis,←w,z,ite_true] using (parameters c).1
    have v := p.middle
    unfold Good at v
    rw [←y] at s
    exact SigmaLocalShape.reverse_eq p.second t.second x
      (SigmaLocalShape.center_eq z) (by rw [←y];exact SigmaLocalShape.center_eq z)
      (by omega) (by omega) (by omega) l s
  exact resolve c p.last (by rw [p.second,t.second,u])

#print axioms last_eq
end
end SigmaLastRows

/-! Build a finite set of possible last rows by selecting at most one result for each triple of records. -/

namespace SigmaLastRows
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}

def labels (B : ℕ) := table B ×ˢ table B ×ˢ table B

def Describes (y : Label) (r : Frame) :=
  ∃ f g,Three f g r ∧ label f g r=y

def read (y : Label) : Frame :=
  if h : ∃ r, Describes y r then Classical.choose h else (0,0)

def alphabet (B : ℕ) : Finset Frame := (labels B).image read

lemma selected (p : Three f g r₀) : read (label f g r₀)=r₀ := by
  have h : ∃ r, Describes (label f g r₀) r := ⟨r₀,f,g,p,rfl⟩
  unfold read
  split
  · obtain ⟨f',g',t,e⟩ := Classical.choose_spec h
    exact last_eq t p e
  next l => exact (l h).elim

theorem alphabet_card (u : 2≤ B) : (alphabet B).card≤ B^177 := by
  have h := SigmaLocalShape.table_card u
  apply card_image_le.trans
  rw [labels,card_product,card_product]
  apply (Nat.mul_le_mul h (Nat.mul_le_mul h h)).trans
  rw [←pow_add,←pow_add]

lemma member (p : Three f g r₀) (e : label f g r₀∈labels B) : r₀∈alphabet B :=
  mem_image.mpr ⟨_,e,selected p⟩

#print axioms selected
#print axioms alphabet_card
#print axioms member
end
end SigmaLastRows

/-! Choose the center of the earliest row of the triple. All three cyclic codes lie in the same finite table, even if the last row has no prescribed successor. -/

namespace SigmaLastRows
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}

lemma code_mem (w : SigmaLocalShape.Chain K B Z L) (p : i≤ K)
    (a : axis (shift z (Z i))∈lines B) (b : axis f∈lines B) (c : axis g∈lines B) :
    code (shift z (Z i)) f g∈table B := by
  obtain ⟨x,y⟩ := w.lead_small p
  have v := w.good i p
  unfold Good at v
  simp only [code,table,mem_product,mem_range,mem_univ]
  refine ⟨a,b,c,?_,?_,?_,trivial⟩
  · simp only [shift,SigmaLocalShape.move_deg];omega
  · simp only [shift,SigmaLocalShape.move_lc];exact SigmaLocalShape.grid_mem x
  simp only [shift,SigmaLocalShape.move_lc];exact SigmaLocalShape.grid_mem y

theorem normalize (w : SigmaLocalShape.Chain K B Z L) (p : i+2≤ K) :
    ∃ z : ℤ,shift z (Z (i+2))∈alphabet B := by
  obtain ⟨V,vc⟩ := w.centers
  have e := w.entry_mem vc p
  have a := e
  simp only [entry,code,table,mem_product] at a
  have b : Three (shift (V i) (Z i)) (shift (V i) (Z (i+1))) (shift (V i) (Z (i+2))) := by
    refine ⟨(w.good i (by omega)).shifted _,(w.good (i+1) (by omega)).shifted _,
      (w.good _ p).shifted _,?_,SigmaLocalShape.translate_step (w.step _ (by omega)) _,
      SigmaLocalShape.translate_step (w.step (i+1) p) _⟩
    simp only [shift,SigmaLocalShape.move_deg]
    exact w.pair (i+1) p
  refine ⟨V i,member b (mem_product.mpr ⟨e,mem_product.mpr ⟨?_,?_⟩⟩)⟩
  · exact code_mem w (by omega) a.2.1 a.2.2.1 a.1
  exact code_mem w p a.2.2.1 a.1 a.2.1

theorem later (w : SigmaLocalShape.Chain K B Z L) (l : 2≤ i) (p : i≤ K) :
    ∃ z : ℤ,shift z (Z i)∈alphabet B := by
  obtain ⟨x,h⟩ := Nat.exists_eq_add_of_le l
  rw [add_comm] at h
  subst i
  exact normalize w p

#print axioms code_mem
#print axioms normalize
#print axioms later
end
end SigmaLastRows
