import SigmaSkippingAll

/-! A short list of pairs records the start of every run in which the first base and either of the next two bases belong to a prescribed set. -/

namespace SigmaRepeatVisits
noncomputable section
open Filter Finset
open scoped Classical
open SigmaTurning (Run)
open SigmaArms (Plane)
open SigmaGridCurve (Curve)
open SigmaRigidPaths (OnAny)
open SigmaReturns (Meet Fits reduce step)
open SigmaPrefixList (double relax)

variable {N H q r z a b c i j k n d h : ℕ}
variable {Q A : ℕ → ℕ} {V S T : Finset ℕ} {J U : Finset (ℕ × ℕ)}
variable {D : Finset Plane} {s : ℕ → ℕ}

def Covers (N : ℕ) (V : Finset ℕ) (U : Finset (ℕ × ℕ)) :=
  ∀ Q A, Run N 4 Q A → Q 0∈V → Q 1∈V ∨ Q 2∈V → (Q 0,A 0)∈U

theorem near :
    ∀ᶠ N : ℕ in atTop,∀ V : Finset ℕ,V.card^384≤ N →
      ∃ J : Finset (ℕ × ℕ),J.card^(2*192)≤ N^(2*192-1) ∧ Covers N V J := by
  filter_upwards [SigmaSkipping.many,SigmaCollision.adjacent 192 (by decide),
    eventually_ge_atTop (2^(2*192)),eventually_ge_atTop 1] with N f g c o
  intro V v
  let B := V ×ˢ V
  have b : B.card^192≤ N := by
    unfold B
    rw [card_product,←sq,←pow_mul,show 2*192=384 by decide]
    exact v
  obtain ⟨W,x,y⟩ := f B b
  choose D d w using fun p : ℕ × ℕ => g p.1 p.2
  let U := B.biUnion D
  have a : U.card^192≤ N^191 := by
    rcases B.eq_empty_or_nonempty with h|u
    · simp [U,h]
    obtain ⟨p,_,m⟩ := exists_max_image B (fun p => (D p).card) u
    apply (Nat.pow_le_pow_left (card_biUnion_le_card_mul _ _ _ m) _).trans
    rw [mul_pow]
    exact (Nat.mul_le_mul b (d p)).trans
      (by rw [←sq];exact Nat.pow_le_pow_right o (by decide))
  refine ⟨U∪W,double (m:=192) a x (by decide) c,?_⟩
  intro Q A r u h
  rcases h with t|t
  · have j := mem_product.mpr (show (Q 0,Q 1).1∈V ∧ (Q 0,Q 1).2∈V from ⟨u,t⟩)
    have e := w (Q 0,Q 1) _ _ _ _ _ _ (step r (by decide : 0<4))
      (step r (by decide : 1<4)) (step r (by decide : 2<4))
    exact mem_union_left _ (mem_biUnion.mpr ⟨_,j,e⟩)
  exact mem_union_right _ (y _ _ (mem_product.mpr ⟨u,t⟩) _ _ r rfl rfl)

#print axioms near
end
end SigmaRepeatVisits

/-! Count two nearby visits by charging the first to one of three finite sets. Both curves and both prime residues may be chosen independently. -/

namespace SigmaRepeatVisits
noncomputable section
open Filter Finset
open scoped Classical
open SigmaTurning (Run)
open SigmaArms (Plane)
open SigmaGridCurve (Curve)
open SigmaRigidPaths (OnAny)
open SigmaReturns (Meet Fits reduce step)
open SigmaPrefixList (double relax)

variable {N H q r z a b c i j k n d h : ℕ}
variable {Q A : ℕ → ℕ} {V S T : Finset ℕ} {J U : Finset (ℕ × ℕ)}
variable {D : Finset Plane} {s : ℕ → ℕ}

def Close (D : Finset Plane) (Q A : ℕ → ℕ) (i : ℕ) :=
  OnAny D (Q i) (A i) ∧
    (OnAny D (Q (i+1)) (A (i+1)) ∨ OnAny D (Q (i+2)) (A (i+2)))

def Away (D : Finset Plane) (V : Finset ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  OnAny D (Q i) (A i) ∧ min (Q i) (A i)∉V

def rows (Q A : ℕ → ℕ) (S : Finset ℕ) := S.image fun i => (Q i,A i)

lemma charge (w : Run N H Q A) (f : Covers N V J)
    (u : ∀ i≤ H,Meet D N s Q A i → i∈T) (v : ∀ i≤ H,Away D V Q A i → i∈S)
    {R : Finset ℕ} (r : ∀ i∈R,i≤ H ∧ (Meet D N s Q A i ∨ Close D Q A i)) :
    R.card≤(T.card+S.card+J.card+1)*4 := by
  let L := (rows Q A T ∪ rows Q A S) ∪ J
  have l : L.card≤ T.card+S.card+J.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)
  have m (j) (a : j≤ H) (d : Meet D N s Q A j) : (Q j,A j)∈L :=
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j,u _ a d,rfl⟩))
  have y (j) (a : j≤ H) (d : OnAny D (Q j) (A j)) : (Q j,A j)∈L ∨ Q j∈V := by
    rcases le_total (A j) (Q j) with b|b
    · exact .inl (m _ a (.inr ⟨.inl b,d⟩))
    by_cases t : Q j∈V
    · exact .inr t
    have x := v j a ⟨d,by rwa [min_eq_left b]⟩
    exact .inl (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j,x,rfl⟩)))
  apply le_trans _ (Nat.mul_le_mul_right 4 (Nat.add_le_add_right l 1))
  apply SigmaVisitCounts.charge_hits w
  intro i z
  obtain ⟨a,e⟩ := r i z
  refine ⟨a,?_⟩
  intro t
  have p : (Q i,A i)∈L ∨ ((Q i∈V ∧ (Q (i+1)∈V ∨ Q (i+2)∈V)) ∨
      (Q (i+1),A (i+1))∈L ∨ (Q (i+2),A (i+2))∈L) := by
    rcases e with e|⟨c,e⟩
    · exact .inl (m _ a e)
    rcases y i a c with j|j
    · exact .inl j
    rcases e with x|x
    · rcases y (i+1) (by omega) x with h|h
      · exact .inr (.inr (.inl h))
      exact .inr (.inl ⟨j,.inl h⟩)
    rcases y (i+2) (by omega) x with h|h
    · exact .inr (.inr (.inr h))
    exact .inr (.inl ⟨j,.inr h⟩)
  rcases p with b|⟨c,d⟩|b|b
  · exact ⟨0,by decide,b⟩
  · exact ⟨0,by decide,mem_union_right _ (f _ _ (w.part t) c d)⟩
  · exact ⟨1,by decide,b⟩
  exact ⟨2,by decide,b⟩

#print axioms charge
end
end SigmaRepeatVisits

/-! Over an entire run count visits followed by another visit either one or two steps later. Include all previously counted single visits. -/

namespace SigmaRepeatVisits
noncomputable section
open Filter Finset
open scoped Classical
open SigmaTurning (Run)
open SigmaArms (Plane)
open SigmaGridCurve (Curve)
open SigmaRigidPaths (OnAny)
open SigmaReturns (Meet Fits reduce step)
open SigmaPrefixList (double relax)

variable {N H q r z a b c i j k n d h : ℕ}
variable {Q A : ℕ → ℕ} {V S T : Finset ℕ} {J U : Finset (ℕ × ℕ)}
variable {D : Finset Plane} {s : ℕ → ℕ}

lemma sum (p : 0< d) (x : 0< N) (l : 16^(2*d)≤ N)
    (b : a^d≤ N^(d-1)) (e : i^d≤ N^(d-1)) (f : j^d≤ N^(d-1))
    (y : k≤(a+i+j+1)*4) : k^(2*d)≤ N^(2*d-1) := by
  have add (u v : ℕ) (r : u^d≤ N^(d-1)) (s : v^d≤ N^(d-1)) :
      (max u v)^d≤ N^(d-1) := by
    rcases le_total u v with z|z
    · rwa [max_eq_right z]
    rwa [max_eq_left z]
  let M := max (max a i) (max j 1)
  have w : M^d≤ N^(d-1) := add _ _ (add _ _ b e) (add _ _ f (by rw [one_pow];exact Nat.pow_pos x))
  have h : k≤16*M := by unfold M;omega
  apply (Nat.pow_le_pow_left h _).trans
  rw [mul_pow,show M^(2*d)=(M^d)^2 by rw [←pow_mul,mul_comm]]
  apply (Nat.mul_le_mul l (Nat.pow_le_pow_left w 2)).trans
  rw [←pow_mul,←pow_succ',show (d-1)*2+1=2*d-1 by omega]

theorem visits (n h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset Plane,D.card^(8*(912*h))≤ N → (∀ Y∈D,Curve n Y) →
    ∀ H Q A,Run N H Q A → ∀ (s : ℕ → ℕ) (R : Finset ℕ),
      (∀ i∈R,i≤ H ∧ (Meet D N s Q A i ∨ Close D Q A i)) →
        R.card^(2*(32*(912*h)))≤ N^(2*(32*(912*h))-1) := by
  filter_upwards [SigmaReturns.unrestricted n h g,SigmaPlaneVisits.visits n h g,
    near,eventually_ge_atTop ((2*n)^(2*384)),eventually_ge_atTop 1,
    eventually_ge_atTop (16^(2*(32*(912*h))))] with N a b c l x y
  intro D d u H Q A w s R e
  obtain ⟨V,v,z⟩ := b D (reduce (by omega) (by omega) d) u
  have t : V.card^384≤ N := SigmaReturns.combine v (reduce (by omega) (by omega) d) l
  obtain ⟨J,j,r⟩ := c V t
  let T := (range (H+1)).filter fun i => Meet D N s Q A i
  let S := (range (H+1)).filter fun i => Away D V Q A i
  have m := a D d u H Q A w s T (by
    intro i h
    obtain ⟨l,p⟩ := mem_filter.mp h
    exact ⟨Nat.le_of_lt_succ (mem_range.mp l),p⟩)
  have k := z H Q A w S (by
    intro i h
    obtain ⟨l,p⟩ := mem_filter.mp h
    exact ⟨Nat.le_of_lt_succ (mem_range.mp l),Or.inl p⟩)
  have q := charge (T:=T) (S:=S) w r
    (fun _ o p => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le o),p⟩)
    (fun _ o p => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le o),p⟩) e
  exact sum (by omega) x y m (relax x (by omega) k (by omega))
    (relax x (by omega) j (by decide)) q

#print axioms sum
#print axioms visits
end
end SigmaRepeatVisits

/-! Two visits to an arbitrary family and the stronger estimate for bases from a common list. -/

namespace SigmaRepeatVisits
noncomputable section
open Filter Finset
open scoped Classical
open SigmaTurning (Run)
open SigmaArms (Plane)
open SigmaGridCurve (Curve)
open SigmaRigidPaths (OnAny)
open SigmaReturns (Meet Fits reduce step)
open SigmaPrefixList (double relax)

variable {N H q r z a b c i j k n d h : ℕ}
variable {Q A : ℕ → ℕ} {V S T : Finset ℕ} {J U : Finset (ℕ × ℕ)}
variable {D : Finset Plane} {s : ℕ → ℕ}

def Again (H i : ℕ) (F : ℕ → Prop) := F i ∧ ∃ j : ℕ,0< j ∧ j≤2 ∧ i+j≤ H ∧ F (i+j)

theorem two (n h : ℕ) (g : 110≤ h) :
    ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset Plane,D.card^(8*(912*h))≤ N → (∀ Y∈D,Curve n Y) →
    ∀ H Q A,Run N H Q A → ∀ S : Finset ℕ,
      (∀ i∈S,Again H i (fun j => OnAny D (Q j) (A j))) →
        S.card^(2*(32*(912*h)))≤ N^(2*(32*(912*h))-1) := by
  filter_upwards [visits n h g] with N e
  intro D d v H Q A r S x
  apply e D d v H Q A r (fun _ => 0)
  intro i b
  obtain ⟨m,j,p,q,y,z⟩ := x i b
  refine ⟨by omega,Or.inr ⟨m,?_⟩⟩
  rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
  · exact Or.inl z
  exact Or.inr z

theorem bases :
    ∀ᶠ N : ℕ in atTop,∀ V : Finset ℕ,V.card^384≤ N →
    ∀ H Q A,Run N H Q A → ∀ S : Finset ℕ,
      (∀ i∈S,Again H i (fun j => Q j∈V)) →
        S.card^(2*(2*192))≤ N^(2*(2*192)-1) := by
  filter_upwards [near,eventually_ge_atTop ((2*(4+2))^(4*(2*192)))] with N f y
  intro V v H Q A r S x
  obtain ⟨J,z,w⟩ := f V v
  have c : S.card≤(J.card+1)*4 := by
    apply SigmaVisitCounts.charge_hits r
    intro i b
    obtain ⟨m,j,p,q,u,t⟩ := x i b
    refine ⟨by omega,fun d => ⟨0,by decide,w _ _ (r.part d) m ?_⟩⟩
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · exact Or.inl t
    exact Or.inr t
  exact SigmaVisitCounts.charge (n:=4) (by decide) y z
    (c.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

#print axioms two
#print axioms bases
end
end SigmaRepeatVisits
