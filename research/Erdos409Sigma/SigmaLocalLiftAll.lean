import SigmaShiftsAll

/-! A large prime cannot divide every value of a small-leading-coefficient integer polynomial at more than its degree many inputs in the window. -/

namespace SigmaLocalLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}

lemma nonvanish (h : F.leadingCoeff≠0) (l : F.leadingCoeff.natAbs< p) :
    F.map (Int.castRingHom (ZMod p))≠0 := by
  have b : Int.castRingHom (ZMod p) F.leadingCoeff≠0 := by
    intro y
    have k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp y
    have v := Int.natAbs_le_of_dvd_ne_zero k h
    rw [Int.natAbs_natCast] at v
    omega
  have g := leadingCoeff_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod p)) b
  intro e
  rw [e,leadingCoeff_zero] at g
  exact b g.symm

theorem few (g : p.Prime) (h : F.leadingCoeff≠0) (l : F.leadingCoeff.natAbs< p)
    (s : ∀ t∈S,t< p ∧ (p:ℤ)∣F.eval (t:ℤ)) : S.card≤ F.natDegree := by
  let : Fact p.Prime := ⟨g⟩
  let R := F.map (Int.castRingHom (ZMod p))
  have w : R≠0 := nonvanish h l
  apply le_trans _ ((Multiset.toFinset_card_le R.roots).trans
    ((card_roots' _).trans natDegree_map_le))
  apply card_le_card_of_injOn (fun t : ℕ => (t:ZMod p))
  · intro t a
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots w).mpr
    have e := eval_map_apply (p:=F) (Int.castRingHom (ZMod p)) (t:ℤ)
    simp only [Int.coe_castRingHom,Int.cast_natCast] at e
    exact e.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (s t a).2)
  intro x a y b e
  exact (ZMod.val_natCast_of_lt (s x a).1).symm.trans
    ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt (s y b).1))

#print axioms nonvanish
#print axioms few
end
end SigmaLocalLift

/-! If either factor is constant, a prime larger than the window divides every state. The full state has leading coefficient smaller than that prime. -/

namespace SigmaLocalLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}

def Samples (N : ℕ) (f : Frame) (S : Finset ℕ) :=
  ∀ t∈S,t≤ N ∧ ∃ q a,Row N q a ∧ Record f t q a

lemma constant (k : P.natDegree=0) (a : P.eval (t:ℚ)=(q:ℚ))
    (b : P.eval (u:ℚ)=(r:ℚ)) : q=r := by
  rw [eq_C_of_natDegree_eq_zero k,eval_C] at a b
  exact_mod_cast a.symm.trans b

lemma fixed (h : f.1.natDegree=0 ∨ f.2.natDegree=0)
    (l : Record f t q a) (r : Row N q a) :
    ∃ p : ℕ,p.Prime ∧ N< p ∧ ∀ u x y : ℕ,Record f u x y → p∣y*x^2 := by
  rcases h with h|h
  · refine ⟨q,r.primeQ,r.lowQ,?_⟩
    intro u x y z
    rw [constant h l.1 z.1]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  refine ⟨a,r.primeA,r.lowA,?_⟩
  intro u x y z
  rw [constant h l.2 z.2]
  exact dvd_mul_right _ _

lemma integer_value (m : Models F (start f)) (l : Record f t q a) :
    F.eval (t:ℤ)=(a*q^2:ℕ) := by
  have e : (start f).eval (t:ℚ)=((a*q^2:ℕ):ℚ) := by
    simp only [start,eval_mul,eval_pow,l.1,l.2,Nat.cast_mul,Nat.cast_pow]
  have k := SigmaLocalShape.at_int m t
  rw [Int.cast_natCast,e] at k
  exact_mod_cast k.symm

lemma active (u : Samples N f S) (m : Models F (start f))
    (l : F.leadingCoeff.natAbs≤ N) (d : F.natDegree=5) (c : 5< S.card) :
    0< f.1.natDegree ∧ 0< f.2.natDegree := by
  by_contra r
  obtain ⟨t,k⟩ := card_pos.mp (show 0< S.card by omega)
  obtain ⟨_,q,a,h,y⟩ := u t k
  obtain ⟨p,g,z,e⟩ := fixed (by omega) y h
  have n := leadingCoeff_ne_zero.mpr (show F≠0 by intro j;rw [j,natDegree_zero] at d;omega)
  apply c.not_ge
  rw [←d]
  apply few g n (l.trans_lt z)
  intro w j
  obtain ⟨i,x,b,_,v⟩ := u w j
  rw [integer_value m v]
  exact ⟨i.trans_lt z,by exact_mod_cast e w x b v⟩

#print axioms constant
#print axioms fixed
#print axioms integer_value
#print axioms active
end
end SigmaLocalLift

/-! An exact next pair with six samples is automatically an integral quintic row. Neither a further lattice selection nor a new leading coefficient is needed. -/

namespace SigmaLocalLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}

lemma advance_degree (w : Good f) : (finish f).natDegree=5 := by
  have p := w.total
  unfold Good at w
  have a : 0< f.1.natDegree := by omega
  have b : 0< f.2.natDegree := by omega
  have d : f.1.natDegree<(f.1^2).natDegree := by rw [natDegree_pow];omega
  have t := natDegree_add_eq_left_of_natDegree_lt d
  have e : (1:ℚ[X]).natDegree<(f.1^2+f.1).natDegree := by rw [natDegree_one,t];omega
  have g : (1:ℚ[X]).natDegree< f.2.natDegree := by rw [natDegree_one];exact b
  have x := natDegree_add_eq_left_of_natDegree_lt g
  have y := natDegree_add_eq_left_of_natDegree_lt e
  have u : (1:ℚ[X]).natDegree<((f.2+1)*(f.1^2+f.1+1)).natDegree := by
    rw [natDegree_one,natDegree_mul (SigmaTurning.nz_polynomial (by rw [x];exact b))
      (SigmaTurning.nz_polynomial (by rw [y,t];omega)),x];omega
  rw [finish,natDegree_sub_eq_left_of_natDegree_lt u,
    natDegree_mul (SigmaTurning.nz_polynomial (by rw [x];exact b))
    (SigmaTurning.nz_polynomial (by rw [y,t];omega)),x,y,t,natDegree_pow]
  unfold total at p
  omega

lemma advance_lead (w : Good f) (m : Modelled f L) : (finish f).leadingCoeff=(L:ℚ) := by
  unfold Good at w
  exact (SigmaIntegralPaths.lead (by omega) (by omega)).trans m.lc

theorem lift (w : Good f) (m : Modelled f L) (v : L.natAbs≤ N)
    (e : start g=finish f) (y : Samples N g S) (h : 5< S.card) :
    Good g ∧ Modelled g L := by
  obtain ⟨F,r⟩ := m.whole
  have z : Models F (start g) := e.symm ▸ r
  have d : F.natDegree=5 := z.degree.trans ((congrArg natDegree e).trans (advance_degree w))
  have t : (start g).leadingCoeff=(L:ℚ) := by rw [e,advance_lead w m]
  have b : F.leadingCoeff=L := by exact_mod_cast z.lc.symm.trans t
  obtain ⟨a,k⟩ := active y z (by rw [b];exact v) d h
  have l : total g=5 := (SigmaIntegralPaths.degree a k).symm.trans (z.degree.symm.trans d)
  unfold total at l
  have q : SigmaIntegralPaths.PrimeSamples g.1 S := by
    refine ⟨a,by omega,?_⟩
    intro i p
    obtain ⟨_,x,_,s,u,_⟩ := y i p
    exact ⟨x,s.primeQ,u⟩
  have j : SigmaIntegralPaths.PrimeSamples g.2 S := by
    refine ⟨k,by omega,?_⟩
    intro i p
    obtain ⟨_,_,x,s,_,u⟩ := y i p
    exact ⟨x,s.primeA,u⟩
  obtain ⟨⟨A,o⟩,⟨D,c⟩⟩ := SigmaIntegralPaths.factors j q ⟨F,z⟩
  have p : Models D g.1 := c
  have u : Models A g.2 := o
  refine ⟨by unfold Good;omega,D,A,p,u,p.primitive q,u.primitive j,?_⟩
  rw [start,leadingCoeff_mul,leadingCoeff_pow,p.lc,u.lc] at t
  exact_mod_cast t

#print axioms advance_degree
#print axioms advance_lead
#print axioms lift
end
end SigmaLocalLift

/-! Discard inputs of polynomial branches with five or fewer samples. The cost is linear in the number of branches. -/

namespace SigmaLocalLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}

def nodes (N : ℕ) (g : Frame) :=
  (Icc 1 N).filter (fun t => ∃ q a : ℕ,Row N q a ∧ Record g t q a)

def discard (N : ℕ) (W : Finset Frame) :=
  (W.filter (fun g => (nodes N g).card≤5)).biUnion (nodes N)

lemma discard_card (N : ℕ) (W : Finset Frame) : (discard N W).card≤ W.card*5 :=
  (card_biUnion_le_card_mul _ _ 5 (fun _ l => (mem_filter.mp l).2)).trans
    (Nat.mul_le_mul_right 5 (card_filter_le _ _))

lemma retained (w : Good f) (m : Modelled f L) (v : L.natAbs≤ N)
    (e : start g=finish f) (y : g∈W) (t₀ : 1≤ t) (t₁ : t≤ N)
    (z : t∉discard N W) (d : Row N q a) (k : Record g t q a) :
    Good g ∧ Modelled g L := by
  apply lift (S:=nodes N g) w m v e
  · intro i h
    obtain ⟨l,b⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp l).2,b⟩
  by_contra! n
  exact z (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨y,n⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨t₀,t₁⟩,q,a,d,k⟩⟩)

def EntryBound (N B : ℕ) :=
  ∀ P : ℚ[X],P.natDegree=5 →
    ∃ D : Finset Frame,∃ E : Finset ℕ,D.card≤ B ∧ E.card≤ B ∧
    ∀ t : ℕ,1≤ t → t≤ N → t∉E → ∀ q a : ℕ,Row N q a →
      P.eval (t:ℚ)=(a:ℚ)*q^2 → ∃ g∈D,start g=P ∧ Record g t q a

def Extends (N B : ℕ) (f : Frame) (t : ℕ) :=
  ∀ L : ℤ,Modelled f L → L.natAbs≤ B →
  ∀ q a : ℕ,Row N q a → (finish f).eval (t:ℚ)=(a:ℚ)*q^2 →
    ∃ g : Frame,start g=finish f ∧ Good g ∧ Modelled g L ∧ Record g t q a

lemma extend (w : Good f) (l : B≤ N) (b : EntryBound N B) :
    ∃ E : Finset ℕ,E.card≤ B*6 ∧ ∀ t,1≤ t → t≤ N → t∉E → Extends N B f t := by
  obtain ⟨D,Y,h,j,k⟩ := b _ (advance_degree w)
  refine ⟨Y ∪ discard N D,?_,?_⟩
  · exact (card_union_le _ _).trans ((Nat.add_le_add j ((discard_card N D).trans
      (Nat.mul_le_mul_right _ h))).trans (by omega))
  intro t t₀ t₁ nt L m v q a d c
  obtain ⟨g,y,e,u⟩ := k t t₀ t₁ (fun h => nt (mem_union_left _ h)) q a d c
  have x := retained w m (v.trans l) e y t₀ t₁ (fun h => nt (mem_union_right _ h)) d u
  exact ⟨g,e,x.1,x.2,u⟩

#print axioms discard_card
#print axioms retained
#print axioms extend
end
end SigmaLocalLift

/-! At each normalized row remove inputs near a real root as well. All remaining samples allow the next row to be constructed and the current one to be translated safely. -/

namespace SigmaLocalLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}

def Clear (f : Frame) (t R : ℕ) :=
  ∀ z : ℤ,z.natAbs≤ R →
    1< f.1.eval ((t+z:ℤ):ℚ) ∧ 1< f.2.eval ((t+z:ℤ):ℚ)

def Free (N B : ℕ) (f : Frame) (t : ℕ) :=
  Clear f t (B^140) ∧ Extends N B f t

open SigmaSafeSamples (safe bad bad_card)

lemma room (b : 2≤ B) : B*6+4*(2*B^140+1)≤ B^145 := by
  have p := Nat.le_self_pow (by decide : (140:ℕ)≠0) B
  rw [show 145=5+140 by decide,pow_add]
  exact (show B*6+4*(2*B^140+1)≤2^5*B^140 by omega).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b 5))

lemma one_chart (h : 2≤ B) (l : B≤ N) (b : EntryBound N B) (f : Frame) :
    ∃ E : Finset ℕ,E.card≤ B^145 ∧
    ∀ t,1≤ t → t≤ N → t∉E → Good f → ∀ q a,Row N q a → Record f t q a → Free N B f t := by
  by_cases w : Good f
  swap
  · exact ⟨∅,by simp,fun _ _ _ _ z => (w z).elim⟩
  obtain ⟨Y,v,y⟩ := extend w l b
  refine ⟨Y ∪ (bad f.1 (B^140) ∪ bad f.2 (B^140)),?_,?_⟩
  · apply (card_union_le _ _).trans
    apply le_trans _ (room h)
    apply Nat.add_le_add v
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (bad_card _ _) (bad_card _ _)).trans
    rw [←add_mul]
    exact Nat.mul_le_mul_right _ (by unfold Good at w;omega)
  intro t t₀ t₁ m _ q a d e
  simp only [mem_union,not_or] at m
  refine ⟨?_,y t t₀ t₁ m.1⟩
  intro z p
  exact ⟨safe (by rw [e.1];exact_mod_cast d.primeQ.one_lt) m.2.1 p,
    safe (by rw [e.2];exact_mod_cast d.primeA.one_lt) m.2.2 p⟩

#print axioms room
#print axioms one_chart
end
end SigmaLocalLift

/-! Take a common list of exceptional prime pairs. A sample outside it is safe at the present row and permits a compatible polynomial extension to any actual next row. -/

namespace SigmaLocalLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}

open SigmaShifts (charts charts_card)
open SigmaTurning (pick)

def Uniform (N B : ℕ) (D : Finset (ℕ × ℕ)) :=
  ∀ f∈charts N B,Good f → ∀ t,1≤ t → t≤ N →
    ∀ q a,Row N q a → Record f t q a → (q,a)∉D → Free N B f t

lemma list_bound (p : 2≤ B) (N : ℕ) : (charts N B).card*B^145≤ B^327 := by
  have e : 25≤ B^5 := (show (25:ℕ)≤2^5 by decide).trans (Nat.pow_le_pow_left p 5)
  apply (Nat.mul_le_mul_right _ ((charts_card p N).trans (Nat.mul_le_mul_left _ e))).trans
  rw [←pow_add,←pow_add]

theorem all_charts (p : 2≤ B) (n : B≤ N) (v : EntryBound N B) :
    ∃ D : Finset (ℕ × ℕ),D.card≤ B^327 ∧ Uniform N B D := by
  choose E c y using one_chart p n v
  refine ⟨(charts N B).biUnion (fun f => (E f).image (pick f)),?_,?_⟩
  · exact (card_biUnion_le_card_mul _ _ _ (fun f _ => card_image_le.trans
      (c f))).trans (list_bound p N)
  intro f l w t t₀ t₁ q a r e h
  exact y f t t₀ t₁ (fun u => h (mem_biUnion.mpr ⟨f,l,mem_image.mpr ⟨t,u,e.pick_eq⟩⟩)) w q a r e

#print axioms list_bound
#print axioms all_charts
end
end SigmaLocalLift

/-! The two conclusions for a short input return to the original parameter. This is what lets the same list of exceptional pairs be used at each successive step. -/

namespace SigmaLocalLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}

lemma translated (z : ℤ) (h : (t:ℤ)=z+u) (s : ℤ) :
    (((u+s:ℤ):ℚ)+z)=((t+s:ℤ):ℚ) := by
  exact_mod_cast (show ((u:ℤ)+s)+z=t+s by omega)

lemma unshift (c : (t:ℤ)=z+u) (k : Free N B (shift z f) u) : Free N B f t := by
  refine ⟨?_,?_⟩
  · intro s l
    have a := k.1 s l
    simpa only [shift,SigmaLocalShape.move_eval,translated z c s] using a
  intro L m v q a r e
  have d : (finish (shift z f)).eval (u:ℚ)=(a:ℚ)*q^2 := by
    have j : (u:ℚ)+z=t := by rw [add_comm];exact_mod_cast c.symm
    simpa only [finish,shift,eval_sub,eval_add,eval_mul,eval_pow,eval_one,
      SigmaLocalShape.move_eval,j] using e
  obtain ⟨g,x,p,y,b⟩ := k.2 L (m.shifted z) v q a r d
  obtain ⟨a₀,b₀,c₀⟩ := SigmaShifts.back x y c b
  exact ⟨_,a₀,p.shifted _,b₀,c₀⟩

theorem free (u : Uniform N B D₀) (w : SigmaLocalShape.Chain K B Z L)
    (l : 2≤ i) (p : i≤ K) (n : 0< N) (r : Row N q a) (e : Record (Z i) t q a)
    (o : (q,a)∉D₀) : Free N B (Z i) t := by
  obtain ⟨z,v,b,h,c,j⟩ := SigmaShifts.window w l p n r e
  exact unshift c (u _ j ((w.good i p).shifted z) v b h q a r (SigmaShifts.record_shift e c) o)

#print axioms translated
#print axioms unshift
#print axioms free
end
end SigmaLocalLift
