import SigmaLeadChoicesAll

/-! One scale controls the divisor counts and the lifting costs. The length exponent k only enters the height bound. -/

namespace SigmaQuarticBudget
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

structure Scale (N k B : ℕ) : Prop where
  big : 300≤ B
  low : B^100≤ N
  high : N≤ B^101
  small : ∀ L : ℤ,L.natAbs≤ N^2 → SigmaQuartic.count L≤ B
  divs : ∀ x : ℕ,x≤ N^2 → x.divisors.card≤ B
  short : ∀ L : ℤ,L.natAbs≤ N^2 → (SigmaQuartic.count L)^(2*k)≤ N

lemma Scale.size (a : Scale N k B) : 2≤ N :=
  (show 2≤ B by have := a.big;omega).trans
    ((Nat.le_self_pow (by decide : (100:ℕ)≠0) _).trans a.low)

lemma step (n : (max 300 (2^100))^100≤ N) :
    300≤ budget 100 N ∧ N≤(budget 100 N)^101 := by
  let B := budget 100 N
  have r : max 300 (2^100)≤ B := (Nat.le_nthRoot_iff (by decide : 100≠0)).mpr n
  have h := (le_max_left _ _).trans r
  have g := (le_max_right _ _).trans r
  have e : N<(B+1)^100 := by
    by_contra! y
    have i : B+1≤ B := (Nat.le_nthRoot_iff (by decide : 100≠0)).mpr y
    omega
  refine ⟨h,e.le.trans ?_⟩
  apply (Nat.pow_le_pow_left (show B+1≤2*B by omega) 100).trans
  rw [mul_pow]
  change 2^100*B^100≤ B^(100+1)
  rw [pow_succ' B 100]
  exact Nat.mul_le_mul_right _ g

theorem scales (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,Scale N k (budget 100 N) := by
  filter_upwards [SigmaQuartic.small 2 100 (by decide),SigmaLattice.divisors 2 100 (by decide),
    SigmaQuartic.small 2 (2*k) (by omega),eventually_ge_atTop ((max 300 (2^100))^100)]
    with N q v r n
  have h := step n
  exact ⟨h.1,SigmaShortStart.max_pow (by decide) _,h.2,
    fun _ i => (Nat.le_nthRoot_iff (by decide : 100≠0)).mpr (q _ i),
    fun _ i => (Nat.le_nthRoot_iff (by decide : 100≠0)).mpr (v _ i),r⟩

#print axioms Scale.size
#print axioms step
#print axioms scales
end
end SigmaQuarticBudget

/-! The radius B^26 suffices for the window count, while B^55 bounds the absolute slope of the linear prime. -/

namespace SigmaQuarticBudget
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

lemma Scale.pos (a : Scale N k B) : 0< B := by have := a.big;omega

lemma Scale.radius (a : Scale N k B) : N≤(B^26)^4 := by
  rw [←pow_mul]
  exact a.high.trans (Nat.pow_le_pow_right a.pos (by decide))

set_option exponentiation.threshold 12000 in
lemma Scale.width (a : Scale N k B) (h : L.natAbs^100< N^105) :
    2*L.natAbs≤(B^55)^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : (100:ℕ)≠0)).mp
  rw [mul_pow]
  have b : 2≤ B := by have := a.big;omega
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left b 100)
    (h.le.trans (Nat.pow_le_pow_left a.high 105))).trans
  rw [←pow_mul B 101,←pow_add,←pow_mul B 55,←pow_mul]
  exact Nat.pow_le_pow_right a.pos (by decide)

lemma Scale.narrow (a : Scale N k B) : (B^55)^2< N^2 := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left a.low 2)
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_lt_pow_right (by have := a.big;omega) (by decide)

lemma Scale.room (a : Scale N k B) : (20*B^26*(5*B))^2≤ N := by
  have b : 100≤ B := by have := a.big;omega
  have h : 20*B^26*(5*B)≤ B^28 := by
    rw [show 20*B^26*(5*B)=100*B^27 by ring]
    exact (Nat.mul_le_mul_right _ b).trans_eq (pow_succ' B 27).symm
  apply (Nat.pow_le_pow_left h 2).trans
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right a.pos (by decide : 28*2≤100)).trans a.low

lemma Scale.cost (a : Scale N k B) (e : L.natAbs≤ N^2) :
    SigmaQuarticStep.cost L (B^26) (B^55) B≤ B^85 := by
  have h := a.small L e
  unfold SigmaQuarticStep.cost
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h
    (Nat.mul_le_mul_right _ h)))).trans
  rw [show B*(B*(3*B^55))*(20*B^26)*(5*B)=300*B^84 by ring]
  exact (Nat.mul_le_mul_right _ a.big).trans_eq (pow_succ' B 84).symm

#print axioms Scale.radius
#print axioms Scale.width
#print axioms Scale.narrow
#print axioms Scale.room
#print axioms Scale.cost
end
end SigmaQuarticBudget

/-! Take the union over possible first jumps. This pair list is fixed before the length and the run are chosen. -/

namespace SigmaQuarticBudget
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

lemma one (a : Scale N k B) (w : BoundTwo N B) (L : ℤ) :
    ∃ E : Finset (ℕ × ℕ),E.card≤ B^85 ∧ (L.natAbs≤(B^55)^2 → CanRise N L E) := by
  by_cases h : L.natAbs≤(B^55)^2
  · have l := h.trans_lt a.narrow
    obtain ⟨E,c,u⟩ := SigmaQuarticStep.extend w l a.size a.radius (pow_pos a.pos _) h
    exact ⟨E,c.trans (a.cost l.le),fun _ => u⟩
  exact ⟨∅,by simp,fun i => (h i).elim⟩

lemma pair_list (a : Scale N k B) (w : BoundTwo N B) (L : ℤ) :
    ∃ E : Finset (ℕ × ℕ),E.card≤ B^87 ∧
      (L≠0 → L.natAbs^100< N^105 → ∀ K,N≤ K^k → Covers N K L E) := by
  by_cases h : L.natAbs^100< N^105
  swap
  · exact ⟨∅,by simp,fun _ j => (h j).elim⟩
  choose E c u using one a w
  have x := a.width h
  have r : L.natAbs≤ N^2 := by have := a.narrow;omega
  have s : (jumps L).card≤ B^2 := by
    have y := (jumps_card L).trans (Nat.add_le_add (a.divs _ r) le_rfl)
    have p := a.big
    exact y.trans (by nlinarith)
  refine ⟨(jumps L).biUnion E,?_,?_⟩
  · apply (card_biUnion_le_card_mul _ _ _ (fun i _ => c i)).trans
    exact (Nat.mul_le_mul_right _ s).trans_eq (pow_add B 2 85).symm
  intro m _ K y L₀ j _ Q₀ A₀ f e
  have b := j.bound.trans x
  have t := too_short a.size y (a.short L₀ (b.trans a.narrow.le))
  obtain ⟨i,q,d,z⟩ := SigmaQuarticStep.force (u _ b) t f e
  exact ⟨i,q,d,mem_biUnion.mpr ⟨L₀,jumps_mem m j,z⟩⟩

lemma enlarge (p : Covers N K L D₀) (r : D₀⊆E₀) : Covers N K L E₀ := by
  intro L₀ j v Q₀ A₀ a b
  obtain ⟨i,u,l,e⟩ := p L₀ j v Q₀ A₀ a b
  exact ⟨i,u,l,r e⟩

#print axioms one
#print axioms pair_list
#print axioms enlarge
end
end SigmaQuarticBudget

/-! For each rational quartic, the same exceptional pairs control the number of avoiding inputs for all lengths above the threshold. -/

namespace SigmaQuarticBudget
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

def Saving (N k : ℕ) (P : ℚ[X]) (D₀ : Finset (ℕ × ℕ)) :=
  ∀ K,N≤ K^k → ∀ S : Finset ℕ,Candidates N K D₀ P S → S.card^100≤ N^99

theorem union_bound (a : Scale N k B) (w : BoundTwo N B)
    (g : J₀.card≤ B) (v : Dense N 100 P J₀) :
    ∃ E : Finset (ℕ × ℕ),E.card≤ B^88 ∧ Saving N k P E := by
  choose E c u using pair_list a w
  refine ⟨J₀.biUnion E,?_,?_⟩
  · apply (card_biUnion_le_card_mul _ _ _ (fun i _ => c i)).trans
    exact (Nat.mul_le_mul_right _ g).trans_eq (pow_succ' B 87).symm
  intro K y S i
  by_contra! z
  obtain ⟨R,L,j,T,r,m,p,o,b⟩ := v K _ S i z
  have e := enlarge (u L m p K y) (subset_biUnion_of_mem E j)
  have l := SigmaQuarticStep.limited (by have := a.size;omega) a.radius w
    ((a.width p).trans_lt a.narrow) r e b
  exact o.not_ge ((Nat.pow_le_pow_left l 2).trans a.room)

theorem conditional (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,BoundTwo N (budget 100 N) →
      ∀ P : ℚ[X],P.natDegree=4 →
        ∃ E : Finset (ℕ × ℕ),E.card^100≤ N^88 ∧ Saving N k P E := by
  filter_upwards [scales k p,SigmaLeadChoices.dense 100 100 (by decide) (by decide)] with N a y
  intro w P d
  obtain ⟨J,c,v⟩ := y P d
  obtain ⟨E,h,m⟩ := union_bound a w ((Nat.le_nthRoot_iff (by decide : 100≠0)).mpr c) v
  refine ⟨E,(Nat.pow_le_pow_left h 100).trans ?_,m⟩
  rw [←pow_mul,mul_comm 88,pow_mul]
  exact Nat.pow_le_pow_left a.low _

#print axioms union_bound
#print axioms conditional
end
end SigmaQuarticBudget
