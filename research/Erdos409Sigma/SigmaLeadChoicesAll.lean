import SigmaQuarticStepAll

/-! Record that the selected common step is a divisor of the original denominator, even after successive divided differences. -/

namespace SigmaLeadChoices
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

def AlignedDivisor (F : ℤ[X]) (D : ℕ) (S : Finset ℕ) :=
  ∃ v : ℕ,0< v ∧ v∣D ∧ Common v S ∧
    ∀ q∈S,∀ k : ℕ,v∣k → C (D:ℤ)∣F.comp (line q k)

lemma empty (F : ℤ[X]) (D : ℕ) : AlignedDivisor F D ∅ :=
  ⟨1,by decide,one_dvd D,by simp [Common],by simp⟩

theorem extract (p : 0< D) (h : F.natDegree≤ d) (w : Values F D S) :
    ∃ U⊆S,S.card≤ U.card*D.divisors.card^d ∧ AlignedDivisor F D U := by
  induction d generalizing F S with
  | zero =>
    refine ⟨S,Subset.rfl,by simp,1,by decide,one_dvd D,by simp [Common],?_⟩
    intro q a k _
    have y := w q a
    have f := eq_C_of_natDegree_le_zero h
    rw [f,eval_C] at y
    rw [f,C_comp]
    exact map_dvd C y
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with e|⟨q,j⟩
    · subst S
      exact ⟨∅,Subset.rfl,by simp,empty _ _⟩
    obtain ⟨G,g⟩ := X_sub_C_dvd_sub_C_eval (p:=F) (a:=(q:ℤ))
    obtain ⟨v,b,T,s,c,a⟩ := select p q S
    have r := Nat.pos_of_mem_divisors b
    obtain ⟨U,y,n,l,z,q',x,t⟩ := ih ((natDegree_C_mul_le (v:ℤ) G).trans (lower h g))
      (divided w j g s a)
    have i := fun u (k : u∈U) => common_tag a u (y k)
    refine ⟨U,y.trans s,c.trans ?_,l.lcm v,Nat.lcm_pos z r,Nat.lcm_dvd q' (Nat.mem_divisors.mp b).1,join x i,?_⟩
    · rw [pow_succ,←mul_assoc]
      exact Nat.mul_le_mul_right _ n
    intro u e k o
    exact restore (w q j) g (i u e) ((Nat.dvd_lcm_right _ _).trans o)
      (t _ e k ((Nat.dvd_lcm_left _ _).trans o))

lemma lift (h : AlignedDivisor F D S) (s : S.Nonempty) :
    ∃ q v : ℕ,∃ T : Finset ℕ,0< v ∧ v∣D ∧ T.card=S.card ∧ C (D:ℤ)∣F.comp (line q v) ∧
      ∀ i∈T,q+v*i∈S := by
  obtain ⟨v,p,d,a,b⟩ := h
  let q := S.min' s
  have j : q∈S := min'_mem _ _
  let f := fun x : ℕ => (x-q)/v
  have z (x : ℕ) (k : x∈S) : q+v*f x=x := by
    have l : q≤ x := min'_le _ _ k
    have d : v∣x-q := Int.natCast_dvd_natCast.mp (by rw [Int.ofNat_sub l];exact a x k q j)
    unfold f
    rw [Nat.mul_div_cancel' d]
    omega
  refine ⟨q,v,S.image f,p,d,card_image_iff.mpr ?_,b _ j _ dvd_rfl,?_⟩
  · intro x hx y hy xy
    exact (z _ hx).symm.trans ((congrArg (fun t => q+v*t) xy).trans (z _ hy))
  intro i h
  obtain ⟨x,o,rfl⟩ := mem_image.mp h
  rwa [z x o]

#print axioms extract
#print axioms lift
end
end SigmaLeadChoices

/-! Fix the denominator before removing exceptional runs. Every permitted leading coefficient lies in a single list indexed by its divisors. -/

namespace SigmaLeadChoices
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

def value (P : ℚ[X]) (v : ℕ) :=
  if p : ∃ x : ℤ,P.leadingCoeff*(v:ℚ)^P.natDegree=x then p.choose else (0:ℤ)

def leads (P : ℚ[X]) (D : ℕ) : Finset ℤ := D.divisors.image (value P)

lemma leads_card (P : ℚ[X]) (D : ℕ) : (leads P D).card≤ D.divisors.card :=
  card_image_le

lemma affine_lead (u : ℕ) (p : 0< v) : (affine u v).leadingCoeff=(v:ℚ) := by
  rw [leadingCoeff, SigmaIntegralPaths.affine_deg u p]
  simp [affine,line]

lemma included (m : v∈D.divisors) (e : (within P u v).leadingCoeff=(L:ℚ)) :
    L∈leads P D := by
  have p := Nat.pos_of_mem_divisors m
  rw [within,leadingCoeff_comp (by rw [SigmaIntegralPaths.affine_deg u p];decide),
    affine_lead u p] at e
  refine mem_image.mpr ⟨v,m,?_⟩
  unfold value
  split
  next j => exact Int.cast_injective (α:=ℚ) (j.choose_spec.symm.trans e)
  next j => exact False.elim (j ⟨L,e⟩)

theorem keep (d h : ℕ) (a : 0< d) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ (P : ℚ[X]) (D : ℕ) (F : ℤ[X]),
    P.natDegree=d → 0< D → D≤ N^60 → Represents F D P →
    ∀ S : Finset ℕ,d< S.card → (∀ t∈S,IntegralAt P t) →
      ∃ T u v,v∈D.divisors ∧ Kept P S T u v ∧ S.card^h≤ N*T.card^h := by
  filter_upwards [SigmaLattice.divisors 60 (d*h) (by positivity)] with N l
  intro P D F z r s e S x g
  have j : Values F D S := by
    intro t i
    obtain ⟨m,o⟩ := g t i
    rw [e.eval o]
    exact dvd_mul_right _ _
  obtain ⟨U,sub,n,y⟩ := extract r ((e.deg r).trans z).le j
  have b : 0< U.card := Nat.pos_of_mul_pos_right ((a.trans x).trans_le n)
  obtain ⟨u,v,T,c,b',q,k,f⟩ := lift y (card_pos.mp b)
  refine ⟨T,u,v,Nat.mem_divisors.mpr ⟨b',r.ne'⟩,
    ⟨c,fun _ j => sub (f _ j),within_whole r e k⟩,?_⟩
  apply (Nat.pow_le_pow_left n h).trans
  rw [mul_pow,q,←pow_mul,mul_comm]
  exact Nat.mul_le_mul_right _ (l D s)

#print axioms leads_card
#print axioms affine_lead
#print axioms included
#print axioms keep
end
end SigmaLeadChoices

/-! Density of avoiding inputs controls the leading coefficient and leaves more than the square root of the scale in one progression. -/

namespace SigmaLeadChoices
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

lemma box {x : ℚ} (p : Miss N K D₀ x) : ∃ n : ℕ,x=(n:ℚ) ∧ n≤ N^5 := by
  obtain ⟨Q₀,A₀,u,e,_⟩ := p
  have h := u.row 0 (Nat.zero_le _)
  exact ⟨_,by rw [e];push_cast;rfl,h.size⟩

def Candidates (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) (S : Finset ℕ) :=
  ∀ t∈S,t≤ N^6 ∧ Miss N K D (P.eval (t:ℚ))

lemma selected (d : P.natDegree=4) (a : Candidates N K D₀ P S)
    (c : 2^4≤ T.card) (k : Kept P S T u v) :
    ∃ L : ℤ,L≠0 ∧ L.natAbs*T.card^4≤ SigmaLattice.cost 4*N^5 ∧ State (within P u v) L := by
  obtain ⟨F,e⟩ := k.integral
  have m : Models F (within P u v) := e
  have j := (within_deg P u k.pos).trans d
  have g := m.degree.trans j
  have h : SigmaLattice.RangeBound F T 1 (N^5) := by
    intro i l
    obtain ⟨x,r,b⟩ := box (a _ (k.from_set i l)).2
    have y : (within P u v).eval (i:ℚ)=((x:ℤ):ℚ) := by
      rw [within_eval,r,Int.cast_natCast]
    rw [m.one.eval y,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,one_mul,one_mul]
    exact b
  have o := SigmaLattice.volume g c h
  rw [one_mul] at o
  refine ⟨F.leadingCoeff,?_,o,j,m.lc,k.integral⟩
  exact leadingCoeff_ne_zero.mpr (by intro r;rw [r,natDegree_zero] at g;omega)

lemma lead_small (h₀ : 3≤ h) (g : L≠0)
    (p : N^(h-1)< S.card^h) (e : (L.natAbs*S.card^4)^h≤ N^(5*h+1)) :
    L.natAbs^h< N^(h+5) := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (N^((h-1)*4)))
  rw [←pow_add,show (h+5)+(h-1)*4=5*h+1 by omega]
  rw [mul_pow,←pow_mul S.card,mul_comm 4 h,pow_mul S.card] at e
  rw [pow_mul N]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    ((Nat.pow_lt_pow_iff_left (by decide : 4≠0)).mpr p)
    (pow_pos (Int.natAbs_pos.mpr g) _)) e

lemma many (n : 0< N) (z : 3≤ h) (p : N^(h-1)< S.card^h)
    (e : S.card^(4*(2*h))≤ N*T.card^(4*(2*h))) : N< T.card^2 := by
  apply (Nat.pow_lt_pow_iff_left (show 4*h≠0 by omega)).mp
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le N)
  rw [←pow_succ',←pow_mul,show 2*(4*h)=4*(2*h) by ring]
  apply lt_of_lt_of_le _ e
  rw [show 4*(2*h)=h*8 by ring,pow_mul S.card]
  apply lt_of_le_of_lt _ ((Nat.pow_lt_pow_iff_left (by decide : 8≠0)).mpr p)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right n (by omega)

#print axioms box
#print axioms selected
#print axioms lead_small
#print axioms many
end
end SigmaLeadChoices

/-! A single list chosen before the pair exceptions works simultaneously for all dense avoiding sets. -/

namespace SigmaLeadChoices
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

def Inputs (N : ℕ) (P : ℚ[X]) :=
  (range (N^6+1)).filter (fun t => IntegralAt P t)

lemma integral (a : Candidates N K D₀ P S) (k : t∈S) : IntegralAt P t := by
  obtain ⟨x,g,_⟩ := box (a _ k).2
  exact ⟨x,by simpa using g⟩

lemma denominator (d : P.natDegree=4) (x : 4<(Inputs N P).card) :
    ∃ D : ℕ,0< D ∧ D≤ N^60 ∧ ∃ F : ℤ[X],Represents F D P := by
  have y (t) (k : t∈Inputs N P) : t≤(N^3)^2 ∧ IntegralAt P t := by
    obtain ⟨b,l⟩ := mem_filter.mp k
    exact ⟨by rw [←pow_mul];exact Nat.le_of_lt_succ (mem_range.mp b),l⟩
  obtain ⟨D,r,s,F,e⟩ := SigmaLattice.denominator 4 d.le x y
  rw [←pow_mul] at s
  exact ⟨D,r,s,F,e⟩

def Dense (N h : ℕ) (P : ℚ[X]) (J₀ : Finset ℤ) :=
  ∀ K D₀,∀ S : Finset ℕ,Candidates N K D₀ P S → N^(h-1)< S.card^h →
    ∃ R : ℚ[X],∃ L∈J₀,∃ T : Finset ℕ,State R L ∧ L≠0 ∧ L.natAbs^h< N^(h+5) ∧
      N< T.card^2 ∧ ∀ t∈T,Miss N K D₀ (R.eval (t:ℚ))

theorem dense (h b : ℕ) (h₀ : 3≤ h) (b₀ : 0< b) :
    ∀ᶠ N : ℕ in atTop,∀ P : ℚ[X],P.natDegree=4 →
      ∃ J₀ : Finset ℤ,J₀.card^b≤ N ∧ Dense N h P J₀ := by
  filter_upwards [keep 4 (4*(2*h)) (by decide) (by omega),SigmaLattice.divisors 60 b b₀,
    eventually_ge_atTop (SigmaLattice.cost 4^(2*h)),eventually_ge_atTop 23,
    eventually_ge_atTop ((2^4)^(4*(2*h)))] with N c l w n r
  intro P y
  have j (S : Finset ℕ) (p : N^(h-1)< S.card^h) :
      ¬S.card^(4*(2*h))≤ N*(2^4)^(4*(2*h)) :=
    fun v => (not_le.mpr p) (SigmaIntegralPaths.sparse (by omega) (by decide : 1≤4) r v)
  have m (S : Finset ℕ) (p : N^(h-1)< S.card^h) : 4< S.card := by
    by_contra! e
    exact j S p ((Nat.pow_le_pow_left (e.trans (by decide : 4≤2^4)) _).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  by_cases u : 4<(Inputs N P).card
  swap
  · refine ⟨∅,by simp [zero_pow b₀.ne'],?_⟩
    intro K D₀ S a p
    apply False.elim
    apply u
    exact (m S p).trans_le (card_le_card (fun t k => mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (a _ k).1),integral a k⟩))
  obtain ⟨D,q,o,F,e⟩ := denominator y u
  refine ⟨leads P D,(Nat.pow_le_pow_left (leads_card P D) b).trans (l D o),?_⟩
  intro K D₀ S a p
  obtain ⟨T,x,v,z,k,g⟩ := c P D F y q o e S (m S p) (fun _ i => integral a i)
  have i : 2^4≤ T.card := by
    by_contra! f
    exact j S p (g.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f.le _)))
  obtain ⟨L,h',f,t⟩ := selected y a i k
  have s := lead_small h₀ h' p (SigmaIntegralPaths.original f g w)
  refine ⟨_,L,included z t.lc,T,t,h',s,many (by omega) h₀ p g,?_⟩
  intro i a'
  rw [within_eval]
  exact (a _ (k.from_set i a')).2

#print axioms integral
#print axioms denominator
#print axioms dense
end
end SigmaLeadChoices

/-! The possibilities at the first transition are also controlled by the number of divisors. -/

namespace SigmaLeadChoices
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

def jumps (L : ℤ) : Finset ℤ :=
  insert L (L.natAbs.divisors.image fun p : ℕ => ((p:ℤ)+1)*(L/p))

lemma jumps_card (L : ℤ) : (jumps L).card≤ L.natAbs.divisors.card+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add card_image_le le_rfl)

lemma jumps_mem (l : L≠0) (j : Jump L L₀) : L₀∈jumps L := by
  rcases j with rfl|⟨p,y,h,e,b⟩
  · exact mem_insert_self _ _
  have k : (p:ℤ)∣L := ⟨_,e⟩
  have d := Int.natAbs_dvd_natAbs.mpr k
  rw [Int.natAbs_natCast] at d
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨p,Nat.mem_divisors.mpr ⟨d,Int.natAbs_ne_zero.mpr l⟩,?_⟩
  rw [e,Int.mul_ediv_cancel_left _ (by omega),b]

lemma too_short (n : 2≤ N) (w : N≤ K^k)
    (v : m^(2*k)≤ N) : m< K := by
  by_contra! j
  have a := w.trans (Nat.pow_le_pow_left j k)
  have e := (Nat.pow_le_pow_left a 2).trans
    (by rw [←pow_mul,mul_comm];exact v : (m^k)^2≤ N)
  nlinarith

#print axioms jumps_card
#print axioms jumps_mem
#print axioms too_short
end
end SigmaLeadChoices
