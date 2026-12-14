import SigmaQuarticWindowsAll

/-! A lifting hypothesis for two transitions supplies a uniform five-sample test on each window. -/

namespace SigmaQuarticStep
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
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)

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

structure Path (P : ℚ[X]) (Z : ℕ → Frame) : Prop where
  first : start (Z 0)=P
  step : ∀ i<2,start (Z (i+1))=finish (Z i)

def BoundTwo (N B : ℕ) :=
  ∀ P : ℚ[X],P.natDegree=4 →
    ∃ W : Finset (ℕ → Frame),∃ E : Finset ℕ,W.card≤ B ∧ E.card≤ B ∧
      ∀ t : ℕ,1≤ t → t≤ N → t∉E → ∀ Q₀ A₀,Run N 2 Q₀ A₀ →
        P.eval (t:ℚ)=(A₀ 0:ℚ)*Q₀ 0^2 → ∃ Z∈W,Path P Z ∧ Matches 2 Z t Q₀ A₀

def points (N : ℕ) (Z : ℕ → Frame) :=
  (Icc 1 N).filter (fun t => ∃ Q₀ A₀,Run N 2 Q₀ A₀ ∧ Matches 2 Z t Q₀ A₀)

lemma samples (Z : ℕ → Frame) (j : i≤2) : Samples N (Z i) (points N Z) := by
  intro t y
  obtain ⟨m,Q₀,A₀,w,k⟩ := mem_filter.mp y
  exact ⟨(mem_Icc.mp m).2,_,_,w.row i j,k i j⟩

def discard (N : ℕ) (Z : ℕ → Frame) :=
  if (points N Z).card≤4 then points N Z else ∅

lemma discard_card (N : ℕ) (Z : ℕ → Frame) : (discard N Z).card≤4 := by
  unfold discard
  split
  · assumption
  simp

def Rich (N : ℕ) (P : ℚ[X]) (t : ℕ) (Q₀ A₀ : ℕ → ℕ) :=
  ∃ Z,Path P Z ∧ Matches 2 Z t Q₀ A₀ ∧ 4<(points N Z).card

theorem tests (l : BoundTwo N B) (d : P.natDegree=4) :
    ∃ E : Finset ℕ,E.card≤5*B ∧
      ∀ t : ℕ,1≤ t → t≤ N → t∉E → ∀ Q₀ A₀,Run N 2 Q₀ A₀ →
        P.eval (t:ℚ)=(A₀ 0:ℚ)*Q₀ 0^2 → Rich N P t Q₀ A₀ := by
  obtain ⟨W,U,k,j,w⟩ := l _ d
  refine ⟨U ∪ W.biUnion (discard N),?_,?_⟩
  · have p := card_biUnion_le_card_mul W _ _ (fun Z _ => discard_card N Z)
    exact (card_union_le _ _).trans (by omega)
  intro t a b h Q₀ A₀ r v
  obtain ⟨Z,z,q,u⟩ := w t a b (fun i => h (mem_union_left _ i)) _ _ r v
  refine ⟨Z,q,u,?_⟩
  by_contra! s
  apply h
  apply mem_union_right
  refine mem_biUnion.mpr ⟨Z,z,?_⟩
  unfold discard
  split
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,_,_,r,u⟩
  omega

#print axioms samples
#print axioms discard_card
#print axioms tests
end
end SigmaQuarticStep

/-! Reduce the local polynomial information to a position of the actual prime pair and a lower bound on its height. -/

namespace SigmaQuarticStep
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
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)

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

def AtLeast (L : ℤ) (i q a : ℕ) :=
  ∃ f : Frame,∃ t : ℕ,Listed f L ∧ Record f t q a ∧ i≤ height L (chart f)

lemma AtLeast.bound (x : AtLeast L i q a) : i≤ SigmaQuartic.count L := by
  obtain ⟨f,_,_,_,h⟩ := x
  exact h.trans (height_le L (chart f))

def Entered (L : ℤ) (q a : ℕ) := ∃ L₀,Jump L L₀ ∧ L₀≠0 ∧ AtLeast L₀ 0 q a

lemma Rich.enter (w : Rich N P t Q₀ A₀) (d : State P L) (v : 2*L.natAbs< N^2) :
    Entered L (Q₀ 1) (A₀ 1) := by
  obtain ⟨Z,p,y,h⟩ := w
  rw [←p.first] at d
  obtain ⟨L₀,j,n,z⟩ := SigmaQuarticLift.enter d (p.step 0 (by decide)) (p.step 1 (by decide))
    (samples Z (by decide)) (samples Z (by decide)) (samples Z (by decide)) h v
  exact ⟨L₀,j,n,_,t,z,y 1 (by decide),Nat.zero_le _⟩

lemma Rich.step (w : Rich N (finish f) t Q₀ A₀) (z : Listed f L)
    (v : L.natAbs< N^2) (r : Record f t q a) (j : 3≤ a) :
    AtLeast L (height L (chart f)+1) (Q₀ 0) (A₀ 0) := by
  obtain ⟨Z,p,y,h⟩ := w
  obtain ⟨u,k⟩ := SigmaQuarticLift.advance z p.first (p.step 0 (by decide))
    (samples Z (by decide)) (samples Z (by decide)) h
    (SigmaQuarticWindows.state z).nz v r (y 0 (by decide)) j
  exact ⟨_,t,u,y 0 (by decide),k⟩

#print axioms AtLeast.bound
#print axioms Rich.enter
#print axioms Rich.step
end
end SigmaQuarticStep

/-! For an arbitrary integral quartic state, all but a small number of integer inputs enter the finite list at the first transition. -/

namespace SigmaQuarticStep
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
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)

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

lemma initial (l : BoundTwo N B) (v : 2*L.natAbs< N^2) (w : State P L) (z : ℤ) :
    ∃ E : Finset ℕ,E.card≤5*B ∧
      ∀ t : ℕ,1≤ t → t≤ N → t∉E → ∀ Q₀ A₀,Run N 2 Q₀ A₀ →
        (move z P).eval (t:ℚ)=(A₀ 0:ℚ)*Q₀ 0^2 → Entered L (Q₀ 1) (A₀ 1) := by
  have p := SigmaQuarticWindows.moved w z
  obtain ⟨E,c,h⟩ := tests l p.deg
  exact ⟨_,c,fun t a b u Q₀ A₀ r e => (h t a b u Q₀ A₀ r e).enter p v⟩

theorem start_list (n : 0< N) (p : N≤ M^4) (l : BoundTwo N B)
    (v : 2*L.natAbs< N^2) (w : State P L) :
    ∃ E : Finset ℤ,E.card≤20*M*(5*B) ∧
      ∀ z : ℤ,z∉E → ∀ Q₀ A₀,Run N 2 Q₀ A₀ →
        P.eval (z:ℚ)=(A₀ 0:ℚ)*Q₀ 0^2 → Entered L (Q₀ 1) (A₀ 1) := by
  choose E c y using initial l v w
  let U (z : ℤ) := (E z).image (fun i : ℕ => z+(i:ℤ))
  refine ⟨(windows N M P).biUnion U,?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ _ (fun z _ =>
      show (U z).card≤5*B from card_image_le.trans (c z))).trans
        (Nat.mul_le_mul_right _ (SigmaQuarticWindows.windows_card _ _ _))
  intro z u Q₀ A₀ r e
  have a := r.row 0 (by decide)
  have b : P.eval (z:ℚ)=((A₀ 0*Q₀ 0^2:ℕ):ℚ) := by push_cast;exact e
  obtain ⟨s,j,t,h,k,i⟩ := SigmaQuarticWindows.window n p w b a.size
  have m : t∉E s := fun o => u (mem_biUnion.mpr ⟨s,j,mem_image.mpr ⟨t,o,i.symm⟩⟩)
  apply y s t h k m Q₀ A₀ r
  rw [move_eval,add_comm,←Int.cast_natCast,←Int.cast_add,←i,e]

#print axioms initial
#print axioms start_list
end
end SigmaQuarticStep

/-! Exceptional pairs for a single normalized row depend only on that row and on the scale. -/

namespace SigmaQuarticStep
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
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)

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

lemma slice (w : Run N H Q₀ A₀) (e : i+K≤ H) :
    Run N K (fun j => Q₀ (i+j)) (fun j => A₀ (i+j)) := by
  refine ⟨fun j h => w.row (i+j) (by omega),?_⟩
  intro j h
  exact w.step (i+j) (by omega)

lemma one (l : BoundTwo N B) (v : L.natAbs< N^2) (n : 2≤ N) (f : Frame) :
    ∃ E : Finset (ℕ × ℕ),E.card≤5*B ∧
      (Listed f L → ∀ t : ℕ,1≤ t → t≤ N → ∀ Q₀ A₀,Run N 3 Q₀ A₀ →
        Record f t (Q₀ 0) (A₀ 0) → (Q₀ 0,A₀ 0)∉E →
        AtLeast L (height L (chart f)+1) (Q₀ 1) (A₀ 1)) := by
  by_cases j : Listed f L
  swap
  · exact ⟨∅,by simp,fun m => (j m).elim⟩
  have g := SigmaQuarticLift.next j.1 j.2.1 (SigmaQuarticWindows.state j).nz v
  obtain ⟨U,c,h⟩ := tests l g.deg
  refine ⟨U.image (pick f),card_image_le.trans c,?_⟩
  intro _ t a b Q₀ A₀ r e u
  have z : t∉U := fun m => u (mem_image.mpr ⟨t,m,e.pick_eq⟩)
  have p := h t a b z _ _ (slice (K:=2) (i:=1) r (by decide)) (finish_value e (r.step 0 (by decide)))
  exact p.step j v e (n.trans_lt (r.row 0 (by decide)).lowA)

def CanRise (N : ℕ) (L : ℤ) (E : Finset (ℕ × ℕ)) :=
  ∀ Q₀ A₀,Run N 3 Q₀ A₀ → (Q₀ 0,A₀ 0)∉E →
    ∀ i,AtLeast L i (Q₀ 0) (A₀ 0) → AtLeast L (i+1) (Q₀ 1) (A₀ 1)

def cost (L : ℤ) (M D B : ℕ) :=
  SigmaQuartic.count L*(SigmaQuartic.count L*(3*D))*(20*M)*(5*B)

theorem extend (l : BoundTwo N B) (v : L.natAbs< N^2) (n : 2≤ N)
    (p : N≤ M^4) (d : 0< D) (x : L.natAbs≤ D^2) :
    ∃ E : Finset (ℕ × ℕ),E.card≤ cost L M D B ∧ CanRise N L E := by
  choose U c h using one l v n
  refine ⟨(charts L N M D).biUnion U,?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ _ (fun f _ => c f)).trans
      (Nat.mul_le_mul_right _ (SigmaQuarticWindows.charts_card L N M D d))
  rintro Q₀ A₀ r u i ⟨f,t,w,e,b⟩
  obtain ⟨g,y,k,j,z,a,s,o⟩ := SigmaQuarticWindows.locate_row
    (by omega) p x w (r.row _ (by decide)) e
  obtain ⟨g',t',m,v',l'⟩ := h g k z a s _ _ r o (fun q => u (mem_biUnion.mpr ⟨g,y,q⟩))
  rw [j] at l'
  exact ⟨g',t',m,v',(Nat.succ_le_succ b).trans l'⟩

#print axioms slice
#print axioms one
#print axioms extend
end
end SigmaQuarticStep

/-! The same exceptional pairs work throughout the run. Only a fresh three-transition window is used at each step. -/

namespace SigmaQuarticStep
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
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)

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

theorem force (l : CanRise N L D₀) (p : SigmaQuartic.count L< K)
    (r : Run N (K+3) Q₀ A₀) (u : AtLeast L 0 (Q₀ 1) (A₀ 1)) :
    ∃ i,1≤ i ∧ i≤ K ∧ (Q₀ i,A₀ i)∈D₀ := by
  by_contra! z
  have h (i) (a : i≤ K) : AtLeast L i (Q₀ (i+1)) (A₀ (i+1)) := by
    induction i with
    | zero => exact u
    | succ i ih =>
      exact l _ _ (slice (i:=i+1) r (by omega)) (z (i+1) (by omega) a) i (ih (by omega))
  exact p.not_ge (h K le_rfl).bound

def Covers (N K : ℕ) (L : ℤ) (D₀ : Finset (ℕ × ℕ)) :=
  ∀ L₀,Jump L L₀ → L₀≠0 → ∀ Q₀ A₀,Run N (K+3) Q₀ A₀ →
    AtLeast L₀ 0 (Q₀ 1) (A₀ 1) → ∃ i,1≤ i ∧ i≤ K ∧ (Q₀ i,A₀ i)∈D₀

def Miss (N K : ℕ) (D₀ : Finset (ℕ × ℕ)) (x : ℚ) :=
  ∃ Q₀ A₀,Run N (K+3) Q₀ A₀ ∧ x=(A₀ 0:ℚ)*Q₀ 0^2 ∧
    ∀ i,1≤ i → i≤ K → (Q₀ i,A₀ i)∉D₀

theorem limited (n : 0< N) (p : N≤ M^4) (l : BoundTwo N B)
    (v : 2*L.natAbs< N^2) (w : State P L) (d : Covers N K L D₀)
    (x : ∀ t∈S,Miss N K D₀ (P.eval (t:ℚ))) : S.card≤20*M*(5*B) := by
  obtain ⟨E,c,a⟩ := start_list n p l v w
  apply le_trans _ c
  apply card_le_card_of_injOn (fun t : ℕ => (t:ℤ)) _ Int.ofNat_injective.injOn
  intro t j
  by_contra h
  obtain ⟨Q₀,A₀,r,g,y⟩ := x t j
  obtain ⟨L₀,o,u,m⟩ := a _ h _ _ (slice (i:=0) r (by omega))
    (by simpa using g)
  obtain ⟨i,b,k,z⟩ := d L₀ o u Q₀ A₀ r (by simpa using m)
  exact y i b k z

#print axioms force
#print axioms limited
end
end SigmaQuarticStep
