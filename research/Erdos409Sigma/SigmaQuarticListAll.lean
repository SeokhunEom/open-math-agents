import SigmaQuarticBudgetAll
import SigmaStateListAll

/-! Specialize continuation to two transitions of a quartic, then remove the hypothesis in the divisor argument. -/

namespace SigmaQuarticList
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
open SigmaShifts (overC cdegree locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)
open SigmaLattice (Values Represents Common line select lower restore divided join common_tag IntegralAt)
open SigmaIntegralPaths (Kept within_whole within_deg within_eval)
open SigmaQuarticStep (Miss Covers BoundTwo)
open SigmaLeadChoices (jumps jumps_card jumps_mem too_short Dense Candidates)
open SigmaShortStart (budget)
open SigmaQuarticStep (CanRise)
open SigmaContinuation (Fits Lifted)
open SigmaQuarticBudget (Saving)
open SigmaStateList (Mark read read_eq)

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

theorem entry_bound (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,BoundTwo N (budget k N) := by
  filter_upwards [SigmaContinuation.continuation 4 2 k p] with N y
  intro P w
  obtain ⟨D,E,c,h,l⟩ := y P w.le
  have b : (E ∩ Icc 1 N).card^k≤ N := by
    apply h 0 _ inter_subset_left
    intro t m
    have x := mem_Icc.mp (mem_inter.mp m).2
    omega
  refine ⟨D,E ∩ Icc 1 N,(Nat.le_nthRoot_iff p.ne').mpr c,
    (Nat.le_nthRoot_iff p.ne').mpr b,?_⟩
  intro t t₀ t₁ i Q₀ A₀ r e
  have o : t∉E := fun u => i (mem_inter.mpr ⟨u,mem_Icc.mpr ⟨t₀,t₁⟩⟩)
  obtain ⟨Z,z,a,q⟩ := l t (t₁.trans (Nat.le_self_pow (by decide) _)) o Q₀ A₀ r e
  exact ⟨Z,z,⟨a.first,a.step⟩,q⟩

theorem saving (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ P : ℚ[X],P.natDegree=4 →
      ∃ E : Finset (ℕ × ℕ),E.card^100≤ N^88 ∧ Saving N k P E := by
  filter_upwards [SigmaQuarticBudget.conditional k p,entry_bound 100 (by decide)] with _ a b
  exact a b

#print axioms entry_bound
#print axioms saving
end
end SigmaQuarticList

/-! Recover the exact first pair for each avoiding input. A list for one polynomial may now be used at any mark of that polynomial. -/

namespace SigmaQuarticList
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
open SigmaShifts (overC cdegree locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)
open SigmaLattice (Values Represents Common line select lower restore divided join common_tag IntegralAt)
open SigmaIntegralPaths (Kept within_whole within_deg within_eval)
open SigmaQuarticStep (Miss Covers BoundTwo)
open SigmaLeadChoices (jumps jumps_card jumps_mem too_short Dense Candidates)
open SigmaShortStart (budget)
open SigmaQuarticStep (CanRise)
open SigmaContinuation (Fits Lifted)
open SigmaQuarticBudget (Saving)
open SigmaStateList (Mark read read_eq)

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

def nodes (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) :=
  (range (N^6+1)).filter (fun t : ℕ => Miss N K D (P.eval (t:ℚ)))

def initial (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) :=
  (nodes N K D P).image (fun t : ℕ => read (P.eval (t:ℚ)))

lemma per_state (v : Saving N k P D₀) (h : N≤ K^k) :
    (initial N K D₀ P).card^100≤ N^99 := by
  apply (Nat.pow_le_pow_left card_image_le _).trans
  apply v K h
  intro t e
  obtain ⟨a,b⟩ := mem_filter.mp e
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a),b⟩

def Seen (P : ℚ[X]) (N q a : ℕ) :=
  ∃ t : ℕ,t≤ N^6 ∧ P.eval (t:ℚ)=(a:ℚ)*q^2

def Detect (N K : ℕ) (P : ℚ[X]) (J : Finset (ℕ × ℕ)) :=
  ∀ Q₀ A₀,Run N (K+3) Q₀ A₀ → Seen P N (Q₀ 0) (A₀ 0) →
    ∃ i≤ K+2,(Q₀ i,A₀ i)∈J

def Eligible (N K h : ℕ) (P : ℚ[X]) :=
  ∃ J : Finset (ℕ × ℕ),J.card^h≤ N^(h-1) ∧ Detect N K P J

theorem single (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N≤ K^k → ∀ P : ℚ[X],P.natDegree=4 → Eligible N K 200 P := by
  filter_upwards [saving k p,eventually_ge_atTop (2^200)] with N y n
  intro K m P g
  obtain ⟨E,e,w⟩ := y P g
  have b : E.card^100≤ N^(100-1) :=
    e.trans (Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨E ∪ initial N K E P,SigmaPrefixList.double b (per_state w m) (by decide) n,?_⟩
  rintro Q₀ A₀ r ⟨t,l,a⟩
  by_cases h : ∀ i,1≤ i → i≤ K → (Q₀ i,A₀ i)∉E
  · refine ⟨0,Nat.zero_le _,mem_union_right _ (mem_image.mpr ⟨t,?_,?_⟩)⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),Q₀,A₀,r,a,h⟩
    exact read_eq (r.row 0 (Nat.zero_le _)) a
  push Not at h
  obtain ⟨i,_,z,u⟩ := h
  exact ⟨i,by omega,mem_union_left _ u⟩

#print axioms per_state
#print axioms single
end
end SigmaQuarticList

/-! A common list for several polynomials follows by a finite union. At a marked transition the list can also record signed differences. -/

namespace SigmaQuarticList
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
open SigmaShifts (overC cdegree locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)
open SigmaLattice (Values Represents Common line select lower restore divided join common_tag IntegralAt)
open SigmaIntegralPaths (Kept within_whole within_deg within_eval)
open SigmaQuarticStep (Miss Covers BoundTwo)
open SigmaLeadChoices (jumps jumps_card jumps_mem too_short Dense Candidates)
open SigmaShortStart (budget)
open SigmaQuarticStep (CanRise)
open SigmaContinuation (Fits Lifted)
open SigmaQuarticBudget (Saving)
open SigmaStateList (Mark read read_eq)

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

def Captures (N K : ℕ) (V : Finset ℚ[X]) (J : Finset (ℕ × ℕ)) :=
  ∀ Q₀ A₀,Run N (K+3) Q₀ A₀ → Mark N V (Q₀ 0) (A₀ 0) → ∃ i≤ K+2,(Q₀ i,A₀ i)∈J

lemma family (p : 0< h) (b : V₀.card^(2*h)≤ N)
    (g : ∀ P∈V₀,Eligible N K h P) :
    ∃ J : Finset (ℕ × ℕ),J.card^(2*h)≤ N^(2*h-1) ∧ Captures N K V₀ J := by
  have w (P : ℚ[X]) : ∃ D : Finset (ℕ × ℕ),D.card^h≤ N^(h-1) ∧ (P∈V₀ → Detect N K P D) := by
    by_cases i : P∈V₀
    · obtain ⟨D,c,j⟩ := g _ i
      exact ⟨_,c,fun _ => j⟩
    exact ⟨∅,by simp [zero_pow p.ne'],fun u => (i u).elim⟩
  choose D c j using w
  refine ⟨V₀.biUnion D,?_,?_⟩
  · rcases V₀.eq_empty_or_nonempty with rfl|a
    · simp [show 2*h≠0 by omega]
    obtain ⟨P,_,e⟩ := exists_max_image V₀ (fun P => (D P).card) a
    apply (Nat.pow_le_pow_left (card_biUnion_le_card_mul _ _ _ e) _).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul b (le_refl _)).trans
    rw [mul_comm 2 h,pow_mul (D P).card]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (c P) 2)).trans
    rw [←pow_mul,←pow_succ',show (h-1)*2+1=h*2-1 by omega]
  rintro Q₀ A₀ r ⟨P,t,x⟩
  obtain ⟨i,l,z⟩ := j _ t _ _ r x
  exact ⟨i,l,mem_biUnion.mpr ⟨_,t,z⟩⟩

lemma to_signed (w : Captures N K V₀ D₀) :
    ∃ E : Finset (ℤ × ℤ),E.card≤ D₀.card ∧ SigmaStateList.Signed N K V₀ E := by
  obtain ⟨E,e,z⟩ := SigmaAtlas.exceptional D₀
  refine ⟨E,e,?_⟩
  intro H Q₀ A₀ r j b f
  obtain ⟨i,h,q⟩ := w _ _ (SigmaQuarticStep.slice r (i:=j) b) f
  have g : j+i< H := by omega
  have l := r.row _ g
  exact ⟨j+i,by omega,by omega,z _ _ _ _ q l.primeQ l.primeA (r.step _ g)⟩

#print axioms family
#print axioms to_signed
end
end SigmaQuarticList

/-! Uniform detection from a single value of any one of a growing family of rational quartics. -/

namespace SigmaQuarticList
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
open SigmaShifts (overC cdegree locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)
open SigmaLattice (Values Represents Common line select lower restore divided join common_tag IntegralAt)
open SigmaIntegralPaths (Kept within_whole within_deg within_eval)
open SigmaQuarticStep (Miss Covers BoundTwo)
open SigmaLeadChoices (jumps jumps_card jumps_mem too_short Dense Candidates)
open SigmaShortStart (budget)
open SigmaQuarticStep (CanRise)
open SigmaContinuation (Fits Lifted)
open SigmaQuarticBudget (Saving)
open SigmaStateList (Mark read read_eq)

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

set_option exponentiation.threshold 512 in
theorem pairs (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N≤ K^k →
      ∀ W : Finset ℚ[X],W.card^400≤ N → (∀ P∈W,P.natDegree=4) →
      ∃ J : Finset (ℕ × ℕ),J.card^400≤ N^399 ∧ Captures N K W J := by
  filter_upwards [single k p] with N y
  intro K l W m v
  exact family (h:=200) (by decide) m (fun P a => y K l P (v P a))

set_option exponentiation.threshold 512 in
theorem signed (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N≤ K^k →
      ∀ W : Finset ℚ[X],W.card^400≤ N → (∀ P∈W,P.natDegree=4) →
      ∃ E : Finset (ℤ × ℤ),E.card^400≤ N^399 ∧ SigmaStateList.Signed N K W E := by
  filter_upwards [pairs k p] with N y
  intro K l W m v
  obtain ⟨D,d,u⟩ := y K l W m v
  obtain ⟨E,e,z⟩ := to_signed u
  exact ⟨E,(Nat.pow_le_pow_left e _).trans d,z⟩

lemma Eligible.relax (a : Eligible N K h P) (q : h≤ m) (p : 0< h) (n : 0< N) :
    Eligible N K m P := by
  obtain ⟨D,c,j⟩ := a
  exact ⟨D,SigmaPrefixList.relax n q c p,j⟩

lemma quintic (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ P : ℚ[X],P.natDegree=5 → Eligible N K (76*k) P := by
  filter_upwards [SigmaStateList.pairs k p,eventually_ge_atTop 1] with N y n
  intro K w P g
  obtain ⟨D,c,j⟩ := y K w {P} (by simpa using n) (by simpa using g)
  refine ⟨D,c,?_⟩
  intro Q₀ A₀ r t
  have o : Run N (K+2) Q₀ A₀ :=
    ⟨fun i e => r.row i (by omega),fun i e => r.step i (by omega)⟩
  exact j _ _ o ⟨P,mem_singleton_self P,t⟩

#print axioms pairs
#print axioms signed
#print axioms Eligible.relax
#print axioms quintic
end
end SigmaQuarticList

/-! Combine quartic and quintic marks, with either prime coordinate as graph parameter. -/

namespace SigmaQuarticList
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
open SigmaShifts (overC cdegree locate offsets offsets_card)
open SigmaQuarticLift (State Listed)
open SigmaShortStart (Matches finish_value)
open SigmaQuarticLift (Jump)
open SigmaQuartic (height alphabet_card height_le)
open SigmaQuarticWindows (windows charts)
open SigmaTurning (pick)
open SigmaLattice (Values Represents Common line select lower restore divided join common_tag IntegralAt)
open SigmaIntegralPaths (Kept within_whole within_deg within_eval)
open SigmaQuarticStep (Miss Covers BoundTwo)
open SigmaLeadChoices (jumps jumps_card jumps_mem too_short Dense Candidates)
open SigmaShortStart (budget)
open SigmaQuarticStep (CanRise)
open SigmaContinuation (Fits Lifted)
open SigmaQuarticBudget (Saving)
open SigmaStateList (Mark read read_eq)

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

open SigmaTurning (Model View)

theorem mixed_pairs (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset ℚ[X],W.card^(2*(76*k))≤ N →
        (∀ P∈W,P.natDegree=4 ∨ P.natDegree=5) →
        ∃ J : Finset (ℕ × ℕ),J.card^(2*(76*k))≤ N^(2*(76*k)-1) ∧ Captures N K W J := by
  filter_upwards [single k (by omega),quintic k p,eventually_ge_atTop 1] with N y z n
  intro K l W m v
  refine family (by omega) m ?_
  intro P j
  rcases v P j with d|d
  · exact (y K ((Nat.le_self_pow (by decide) _).trans l) P d).relax (by omega) (by decide) n
  exact z K l P d

theorem mixed (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset ℚ[X],W.card^(2*(76*k))≤ N →
        (∀ P∈W,P.natDegree=4 ∨ P.natDegree=5) →
        ∃ E : Finset (ℤ × ℤ),E.card^(2*(76*k))≤ N^(2*(76*k)-1) ∧ SigmaStateList.Signed N K W E := by
  filter_upwards [mixed_pairs k p] with N y
  intro K l W m v
  obtain ⟨D,d,u⟩ := y K l W m v
  obtain ⟨E,e,z⟩ := to_signed u
  exact ⟨E,(Nat.pow_le_pow_left e _).trans d,z⟩

theorem graphs (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset Frame,W.card^(2*(76*k))≤ N → (∀ f∈W,Model f) →
      ∃ E : Finset (ℤ × ℤ),E.card^(2*(76*k))≤ N^(2*(76*k)-1) ∧
      ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ j,j+(K+3)≤ H →
        View W (Q₀ j) (A₀ j) →
        ∃ i,j≤ i ∧ i< j+(K+3) ∧ ((Q₀ (i+1):ℤ)-Q₀ i,(A₀ (i+1):ℤ)-A₀ i)∈E := by
  filter_upwards [mixed k p] with N x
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
end SigmaQuarticList
