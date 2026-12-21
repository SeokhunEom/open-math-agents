import SigmaLotusPaper
import SigmaBayCharge

/-! Moving the level to mark any countable collection of subpower offsets. -/

/-! Normalize disjoint increments at a fixed power horizon. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}

def radius (k n : ℕ) := Nat.nthRoot (k+3) n
def length (r : ℕ) := 3*r+3
def logs (n : ℕ) := Nat.log 2 (n^7)+1

lemma below (k n : ℕ) : radius k n^(k+3) ≤ n :=
  Nat.pow_nthRoot_le (.inl (by omega : k+3≠0))

lemma above (k n : ℕ) : n<(radius k n+1)^(k+3) :=
  lt_of_not_ge fun e => Nat.not_succ_le_self _ ((Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr e)

lemma apart (s : Sample u x V H K p) (m : ℕ → ℕ) :
    Apart V (tag p m x) (fun _ => True) (slot V p x) (price V p m x) := by
  have f (i j : ℕ) (e : V i=V j) (h : tag p m x i=tag p m x j) (k : p i< p j) :
      slot V p x i+price V p m x i≤ slot V p x j := by
    obtain ⟨b,c⟩ := Prod.mk.inj h
    obtain ⟨y,t⟩ := Prod.mk.inj c
    rw [←b] at y
    have w : p i+m i≤ p j := Nat.ModEq.add_le_of_lt y k
    unfold slot price
    rw [←e]
    exact SigmaGaps.ordered (zero_lt_one.trans (s.chain.gt _))
      (s.chain.inc.monotone (Nat.le_add_right _ _)) (s.chain.inc.monotone w) t
  intro i j _ _ e h a
  rcases lt_or_gt_of_ne (show p i≠p j from fun q => a (s.inject i j e q)) with t|t
  · exact .inl (f i j e h t)
  exact .inr (f j i e.symm h.symm t)

lemma saving (a : 2≤ R) (g : 18*C*L≤ R) (v : 0< n)
    (h : T*R^3 ≤ length R*L*(3*n)) : C*T< n := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (R^3))
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ h).trans_lt
  have z : length R≤6*R := by unfold length;omega
  refine (Nat.mul_le_mul_left C (Nat.mul_le_mul_right (3*n)
    (Nat.mul_le_mul_right L z))).trans_lt ?_
  rw [show C*(6*R*L*(3*n))=n*((18*C*L)*R) by ring]
  apply Nat.mul_lt_mul_of_pos_left _ v
  exact (Nat.mul_le_mul_right R g).trans_lt (by
    rw [←sq]
    exact Nat.pow_lt_pow_right (by omega) (by decide))

#print axioms radius
#print axioms length
#print axioms logs
#print axioms below
#print axioms above
#print axioms apart
#print axioms saving
end
end SigmaIris

/-! For every fixed exponent the chosen horizon has small normalized increase almost everywhere. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}

lemma floor (k : ℕ) (h : r^(k+3)≤ n) : r≤ radius k n :=
  (Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr h

lemma quiet (s : Sample u x V H K p) (k : ℕ) :
    ∀ᶠ i in u,SigmaGaps.charge (V i) (x (p i)) (x (p i+length (radius k (V i))))
      < radius k (V i)^3 := by
  let m i := length (radius k (V i))
  by_contra e
  have a : ∀ᶠ i in u,radius k (V i)^3≤ price V p m x i :=
    (Ultrafilter.eventually_not.mpr e).mono fun _ h => le_of_not_gt h
  apply s.full {i | radius k (V i)^3≤ price V p m x i ∧ x (p i)≤ V i^7}
    (Ultrafilter.mem_coe.mp (a.and (s.runs.mono fun _ h => h.height.2)))
  intro c
  filter_upwards [SigmaTables.log_tables (18*c) 6 (k+3),eventually_ge_atTop (2^(k+3)),
    eventually_gt_atTop 0] with n t g p₀
  intro T f
  let R := radius k n
  let L := length R
  let S := ({L} : Finset ℕ) ×ˢ (range L ×ˢ range (logs n))
  have b : 2≤ R := floor k g
  have j : R^3≤ n := (Nat.pow_le_pow_right (by omega) (by omega : 3≤ k+3)).trans (below k n)
  apply saving b (show 18*c*logs n≤ R from floor k t) p₀
  have y : S.card=L*logs n := by simp [S]
  rw [show length R*logs n=S.card from y.symm]
  apply SigmaGaps.pack (apart s m) (C:=2) _ (j.trans (Nat.le_succ n))
  intro i w
  obtain ⟨⟨q,v⟩,h⟩ := f _ w
  rw [h] at q v
  refine ⟨trivial,h,?_,?_,q⟩
  · have z : m i=L := by unfold m L R;rw [h]
    rw [tag,z]
    exact mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (by unfold L length;omega)),
        mem_range.mpr (Nat.lt_succ_of_le (show Nat.log 2 (x (p i))≤ Nat.log 2 (n^7) from Nat.log_mono_right v))⟩⟩
  rw [slot,h]
  exact SigmaGaps.area p₀

#print axioms floor
#print axioms quiet
end
end SigmaIris

/-! The fifth-power starting size fits the new band after lowering the level by three powers of the radius. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}

lemma room (a : 1≤ R) (m : M<(R+1)^(k+3)) (g : 2 * (2^(k+3))^5 * e≤ R)
    (b : T≤ M^5*e) : 2*T≤ R^(k+16)*(R^k)^4 := by
  have t : M≤ 2^(k+3)*R^(k+3) := by
    rw [←mul_pow]
    exact m.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ 2*((2^(k+3)*R^(k+3))^5*e) :=
      Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left t _)))
    _ = (2*(2^(k+3))^5*e)*(R^(k+3))^5 := by ring
    _ ≤ R*(R^(k+3))^5 := Nat.mul_le_mul_right _ g
    _ = R^(k+16)*(R^k)^4 := by
      rw [←pow_mul,←pow_succ',←pow_mul,←pow_add]
      congr 1
      omega

lemma wide (a : 2≤ R) (t : 8≤ k) (g : 2*(2^(k+3))^5≤ R) (m : M<(R+1)^(k+3)) :
    M≤ (R^k)^2 := by
  have b : 2^(k+3)≤ R := by
    apply le_trans (Nat.le_self_pow (by decide : 5≠0) (2^(k+3)))
    omega
  have w : M≤ (2*R)^(k+3) := m.le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [mul_pow] at w
  apply w.trans
  refine (Nat.mul_le_mul_right _ b).trans ?_
  rw [←pow_succ',←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma bound (a : 1≤ R) (t : 8≤ k) :
    R^(k+16)*(R^k)^4≤ (R^k)^7 := by
  rw [←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right a (by omega)

#print axioms room
#print axioms wide
#print axioms bound
end
end SigmaIris

/-! Convert a small total increment into the factor conditions for every shifted state. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}

structure Window (M R k : ℕ) (x : ℕ → ℕ) (b : ℕ) : Prop where
  floor : R^(k+3)≤ M
  wide : M≤ (R^k)^2
  large : 256≤ R
  count : logs M≤ R
  index : k< logs M
  positive : 8≤ k
  band : (R^(k+16))^degree≤ (R^k)^(degree+1)
  source : ∀ j≤2*R,Shape (R^k) (R^(k+16)) (x (b+j))
  cap : ∀ j≤2*R,x (b+j)≤ (R^k)^7

lemma area {b : ℕ} (s : Chain x)
    (f : R^(k+3)≤ M) (w : M≤ (R^k)^2) (a : 256≤ R)
    (c : logs M≤ R) (i : k< logs M) (t : 8≤ k) (l : 16*degree≤ k)
    (v : 2*x b≤ R^(k+16)*(R^k)^4)
    (q : SigmaGaps.charge M (x b) (x (b+length R))< R^3) : Window M R k x b := by
  have h : 256≤ R^k := a.trans (Nat.le_self_pow (by omega) R)
  have z : R^3≤ M := (Nat.pow_le_pow_right (by omega) (by omega : 3≤ k+3)).trans f
  have y := SigmaGaps.slow (lt_trans zero_lt_one (s.gt b)) (q.trans_le z)
  have g : R^k*(x (b+length R)-x b)< x b := by
    apply lt_of_le_of_lt _ y
    apply Nat.mul_le_mul_right
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [pow_add] at f
    exact (Nat.mul_le_mul_left _ q).trans f
  have r (j : ℕ) (e : j≤2*R+1) : Rough (R^k) (x (b+j)) :=
    SigmaHeavy.rough s (by unfold length;omega) g
  have d (j : ℕ) (e : j≤2*R) : x (b+j)≤ R^(k+16)*(R^k)^4 := by
    apply le_trans _ v
    have n := (Nat.le_mul_of_pos_left _ (by omega : 0< R^k)).trans_lt g
    have := s.inc.monotone (show b+j≤ b+length R by unfold length;omega)
    omega
  have u (j : ℕ) (e : j≤2*R) := (d j e).trans (bound (by omega) t)
  refine ⟨f,w,a,c,i,t,SigmaSail.sizes k l (by omega),?_,u⟩
  intro j e
  have m := r j (by omega)
  refine ⟨m,SigmaHeavy.classify s (by omega) m ?_ (u j e) (d j e)⟩
  rw [add_assoc]
  exact r _ (by omega)

#print axioms Window
#print axioms area
end
end SigmaIris

/-! Select long windows that dominate any prescribed subpower offset. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}

lemma fixed (s : Sample u x V H K p) (t : 8≤ k) (l : 16*degree≤ k) :
    ∀ᶠ i in u,Window (V i) (radius k (V i)) k x (p i) := by
  obtain ⟨E,d,q⟩ := SigmaBay.fifth s
  have w := (SigmaRange.const s.top (2*(2^(k+3))^5)).mul
    (d.add (SigmaRange.const s.top 1) s.top)
  filter_upwards [quiet s k,q,w (k+3),s.top.eventually (eventually_ge_atTop (256^(k+3))),
    s.top.eventually (SigmaReach.logs 6 (k+3))] with i y v g e b
  let R := radius k (V i)
  have a : 256≤ R := floor k e
  have n : 1≤ R := by omega
  have j : 2*(2^(k+3))^5*(E i+1)≤ R := floor k g
  rw [mul_add,mul_one] at j
  have z : k< logs (V i) := by
    by_contra! h
    have u : 2^k≤ V i := by
      refine le_trans ?_ (below k (V i))
      exact (Nat.pow_le_pow_left (by omega : 2≤ R) k).trans (Nat.pow_le_pow_right n (by omega))
    have f := Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) h
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (V i^7)).not_ge
      ((f.trans u).trans (Nat.le_self_pow (by decide : 7≠0) _))
  have r := above k (V i)
  refine area s.chain (below k _) (wide (by omega : 2≤ R) t (by omega) r) a
    (floor k b) z t l (room n r ?_ v) y
  omega

theorem windows (s : Sample u x V H K p) (d : Dash u V m) :
    ∃ A B : ℕ → ℕ,Tendsto A u atTop ∧ Tendsto B u atTop ∧
      (∀ᶠ i in u,m i≤ A i) ∧ (∀ i,A i=radius (B i) (V i)) ∧ ∀ᶠ i in u,Window (V i) (A i) (B i) x (p i) := by
  let k := fun j => j+8+16*degree
  let T i j := m i≤ radius (k j) (V i) ∧ Window (V i) (radius (k j) (V i)) (k j) x (p i)
  obtain ⟨b,e,w⟩ := chooseTime s.top (T:=T) (fun j => ((d (k j+3)).mono fun _ h =>
    floor (k j) h).and (fixed s (by unfold k;omega) (by unfold k;omega)))
  refine ⟨fun i => radius (k (b i)) (V i),k ∘ b,?_,?_,w.mono fun _ h => h.1,fun _ => rfl,w.mono fun _ h => h.2⟩
  · apply tendsto_atTop_mono' _ _ e
    filter_upwards [w] with i h
    have v := h.2.index.trans_le h.2.count
    unfold k at *
    omega
  apply tendsto_atTop_mono _ e
  intro i
  simp only [Function.comp_apply,k]
  omega

#print axioms fixed
#print axioms windows
end
end SigmaIris

/-! At a fixed original level, one exponent occurs often and shifts have bounded multiplicity. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}
open SigmaMyrtle (key fst snd push)
variable {A B : ℕ → ℕ} {S : Set ℕ}

lemma frequent {T : Finset ℕ} (f : T.Nonempty) (B : ℕ → ℕ) (e : ∀ i∈T,B i< L) :
    ∃ t∈T,T.card≤ L*(T.filter fun i => B i=B t).card := by
  let F j := T.filter fun i => B i=j
  obtain ⟨j,w,b⟩ := (T.image B).exists_max_image (fun j => (F j).card) (f.image _)
  obtain ⟨t,a,rfl⟩ := mem_image.mp w
  refine ⟨t,a,?_⟩
  have d : T⊆(range L).biUnion F := by
    intro i h
    exact mem_biUnion.mpr ⟨B i,mem_range.mpr (e i h),mem_filter.mpr ⟨h,rfl⟩⟩
  refine (card_le_card d).trans ?_
  refine (card_biUnion_le_card_mul (range L) F (F (B t)).card ?_).trans_eq ?_
  swap
  · rw [card_range]
  intro j _
  by_cases h : j∈T.image B
  · exact b j h
  have : F j=∅ := eq_empty_iff_forall_notMem.mpr fun i u =>
    h (mem_image.mpr ⟨i,(mem_filter.mp u).1,(mem_filter.mp u).2⟩)
  simp [this]

lemma fibres {T : Finset ℕ} (s : Sample u x V H K p) (g : ∀ i∈T,V i=n ∧ m i≤ R)
    (W : ℕ → ℕ) :
    T.card≤(R+1)*(T.image (key W (fun i => p i+m i))).card := by
  let f := key W (fun i => p i+m i)
  rw [←card_range (R+1),←card_product]
  apply card_le_card_of_injOn (fun i => (m i,f i))
  · intro i t
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (g i t).2),mem_image_of_mem _ t⟩
  intro i hi j hj e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  apply s.inject i j ((g _ hi).1.trans (g _ hj).1.symm)
  have t : p i+m i=p j+m j := by simpa only [f,snd] using congrArg pos b
  omega

#print axioms frequent
#print axioms fibres
end
end SigmaIris

/-! The slack in level size absorbs both the number of exponents and the multiplicity of shifted starts. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}
open SigmaMyrtle (key fst snd push)
variable {A B : ℕ → ℕ} {S : Set ℕ}

def level (A B : ℕ → ℕ) := fun i => A i ^ B i

structure Scale (u : Ultrafilter ℕ) (x V p A B : ℕ → ℕ) : Prop where
  large : Tendsto A u atTop
  tight : Tendsto B u atTop
  root : ∀ i,A i=radius (B i) (V i)
  window : ∀ᶠ i in u,Window (V i) (A i) (B i) x (p i)

lemma budget (n a k c y t : ℕ) (b : 2≤ a) (g : logs n≤ a) (p : a^(k+3)≤ n)
    (e : c*y < a^k) (h : t≤ logs n*((a+1)*y)) : c*t< n := by
  have z : logs n*(a+1)≤ a^3 := by
    rw [show a^3=a*(a*a) by ring]
    apply Nat.mul_le_mul g
    exact (show a+1≤ a*2 by omega).trans (Nat.mul_le_mul_left _ b)
  apply lt_of_lt_of_le _ p
  rw [pow_add]
  refine (Nat.mul_le_mul_left c h).trans_lt ?_
  rw [show c*(logs n*((a+1)*y))=c*y*(logs n*(a+1)) by ring]
  exact (Nat.mul_le_mul_left _ z).trans_lt (Nat.mul_lt_mul_of_pos_right e (by positivity))

lemma scale (s : Sample u x V H K p) (d : Dash u V m) :
    ∃ A B : ℕ → ℕ,Scale u x V p A B ∧ ∀ᶠ i in u,m i≤ A i := by
  obtain ⟨A,B,h,v,e,r,w⟩ := windows s d
  exact ⟨A,B,⟨h,v,r,w⟩,e⟩

lemma Scale.top (v : Scale u x V p A B) : Tendsto (level A B) u atTop := by
  apply tendsto_atTop_mono' _ _ v.large
  filter_upwards [v.window] with i h
  exact Nat.le_self_pow (by have := h.positive; omega : B i≠0) _

#print axioms level
#print axioms Scale
#print axioms budget
#print axioms scale
#print axioms Scale.top
end
end SigmaIris

/-! Project shifted observations onto pairs of the new level and position without losing full density. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}
open SigmaMyrtle (key fst snd push)
variable {A B : ℕ → ℕ} {S : Set ℕ}

lemma Scale.full (v : Scale u x V p A B) (s : Sample u x V H K p)
    (a : ∀ᶠ i in u,m i≤ A i) :
    Full (u.map (key (level A B) (fun i => p i+m i))) first := by
  let F := key (level A B) (fun i => p i+m i)
  intro S e t
  have w : ∀ᶠ i in u,F i∈S := push.mp (show ∀ᶠ i in u.map F,i∈S from Ultrafilter.mem_coe.mpr e)
  let Z := {i | F i∈S ∧ m i≤ A i ∧ Window (V i) (A i) (B i) x (p i)}
  apply s.full Z (Ultrafilter.mem_coe.mp (w.and (a.and v.window)))
  intro c
  obtain ⟨D,h⟩ := eventually_atTop.mp (t c)
  filter_upwards [eventually_ge_atTop (D^2),eventually_gt_atTop 0] with n d y
  intro T g
  rcases T.eq_empty_or_nonempty with j|j
  · simpa [j] using y
  have z (i : ℕ) (l : i∈T) : Window n (A i) (B i) x (p i) := by
    rw [←(g _ l).2]
    exact (g _ l).1.2.2
  obtain ⟨b,hb,r⟩ := frequent j B (fun i l => (z i l).index)
  let U := T.filter fun i => B i=B b
  have k (i : ℕ) (l : i∈U) : A i=A b := by
    obtain ⟨o,f⟩ := mem_filter.mp l
    rw [v.root i,v.root b,(g _ o).2,(g _ hb).2,f]
  have l := z _ hb
  have q : D≤ A b^B b :=
    (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (d.trans l.wide)
  apply budget n (A b) (B b) c (U.image F).card _ (by have := l.large;omega) l.count l.floor
  · apply h _ q
    intro i u
    obtain ⟨t,j,rfl⟩ := mem_image.mp u
    obtain ⟨o,f⟩ := mem_filter.mp j
    refine ⟨(g _ o).1.1,?_⟩
    unfold F
    rw [fst,level,k _ j,f]
  apply r.trans
  apply Nat.mul_le_mul_left
  refine fibres (T:=U) (n:=n) (R:=A b) (m:=m) s ?_ (level A B)
  intro i y
  obtain ⟨o,_⟩ := mem_filter.mp y
  exact ⟨(g _ o).2,(g _ o).1.2.1.trans_eq (k _ y)⟩

#print axioms Scale.full
end
end SigmaIris

/-! The new level supports every row up to the chosen radius, without an injectivity hypothesis on shifts. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}
open SigmaMyrtle (key fst snd push)
variable {A B : ℕ → ℕ} {S : Set ℕ}
open SigmaSail (Run adjacent)
open SigmaLilac (Good allowed)
open SigmaOrchid (Marked)
open SigmaTrio (Distinct)

lemma Window.big {x : ℕ → ℕ} {b : ℕ} (v : Window M R k x b) : 256≤ R^k :=
  v.large.trans (Nat.le_self_pow (by have := v.positive;omega) _)

lemma Window.run {x : ℕ → ℕ} {b i : ℕ} (s : Chain x) (v : Window M R k x b) (e : i≤ R)
    (g : Distinct (R^k) (R^(k+16)) (x (b+i))) : Run (R^k) (R^(k+16)) R x (b+i) := by
  refine ⟨g,⟨by have := s.gt (b+i);omega,v.cap _ (by omega)⟩,?_⟩
  intro j t
  rw [← add_assoc (b+i),add_assoc b i]
  apply adjacent s v.big (v.cap _ (by omega)) v.band (v.source _ (by omega))
  rw [add_assoc]
  exact v.source _ (by omega)

lemma Scale.mark (d : Scale u x V p A B) (s : Sample u x V H K p) (v : ∀ᶠ i in u,m i≤ A i) :
    Marked u x (level A B) (fun i => x (p i+m i)) (fun i => x (p i+m i+1)) := by
  have z : ∀ᶠ i in u, Good ((level A B) i) (A i^(B i+16)) (x (p i+m i)) (x (p i+m i+1)) := by
    filter_upwards [d.window,v,d.large.eventually (eventually_gt_atTop 0)] with i g e h
    apply allowed s.chain g.big (g.cap _ (by omega)) g.band (g.source _ (by omega))
    rw [add_assoc]
    exact g.source _ (by omega)
  choose! a q r y b w using fun i (h : Good ((level A B) i) (A i^(B i+16))
    (x (p i+m i)) (x (p i+m i+1))) => h
  refine ⟨a,q,r,y,b,z.mono fun i h => (w i h).1,?_⟩
  intro t
  refine ⟨A,B,fun i => p i+m i,
    ⟨s.chain,d.top,d.full s v,d.large,d.tight,.of_forall fun _ => rfl,?_⟩,?_⟩
  · filter_upwards [d.window,v,z,t] with i g e h k
    exact g.run s.chain e ((w i h).2 k).1
  filter_upwards [z,t] with i h k
  exact ((w i h).2 k).2

#print axioms Window.big
#print axioms Window.run
#print axioms Scale.mark
end
end SigmaIris

/-! The field of negligible heights is unchanged by the adaptive scale. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}
open SigmaMyrtle (key fst snd push)
variable {A B : ℕ → ℕ} {S : Set ℕ}
open SigmaSail (Run adjacent)
open SigmaLilac (Good allowed)
open SigmaOrchid (Marked)
open SigmaTrio (Distinct)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaTri (cl)
open SigmaSail (All)
open IntermediateField

lemma raise (l : Tendsto V u atTop) (t : Tendsto W u atTop) (b : ∀ᶠ i in u,V i≤ W i^2) :
    Base l ≤ Base t := by
  intro z h
  apply mem_little.mpr
  intro ε p
  filter_upwards [l.eventually (eventually_gt_atTop 0),b,mem_little.mp h (ε/2)
    (by positivity)] with i v j e
  have g : rate V i≤ 2*rate W i := by
    have r := SigmaUltralog.log_le_nat v j
    rw [Nat.cast_pow,Real.log_pow] at r
    simpa only [rate,Nat.cast_ofNat] using r
  exact e.trans ((mul_le_mul_of_nonneg_left g (by positivity : 0≤ ε/2)).trans_eq (by ring))

lemma Scale.base (d : Scale u x V p A B) (l : Tendsto V u atTop) :
    Base d.top=Base l := by
  apply le_antisymm _ (raise l d.top (d.window.mono fun _ h => h.wide))
  apply raise
  filter_upwards [d.window] with i h
  have a := h.large
  exact ((Nat.pow_le_pow_right (by omega : 0< A i)
    (Nat.le_add_right (B i) 3)).trans h.floor).trans (Nat.le_self_pow (by decide) _)

#print axioms raise
#print axioms Scale.base
end
end SigmaIris

/-! Every countable collection of moving offsets admits one finite-rank field closed under all corresponding transitions. -/

namespace SigmaIris
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaBay (tag price slot origin)
open SigmaGaps (Apart)
open SigmaQuota (degree)
variable {M R L T C r e f g : ℕ}
open SigmaMyrtle (key fst snd push)
variable {A B : ℕ → ℕ} {S : Set ℕ}
open SigmaSail (Run adjacent)
open SigmaLilac (Good allowed)
open SigmaOrchid (Marked)
open SigmaTrio (Distinct)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaTri (cl)
open SigmaSail (All)
open IntermediateField
open SigmaQuint (Offset)

def seed (l : Tendsto V u atTop) (x p : ℕ → ℕ) :=
  insert (N u (origin x p)) (Base l : Set (U u))

def current (x p m : ℕ → ℕ) := fun i => x (p i+m i)
def after (x p m : ℕ → ℕ) := fun i => x (p i+m i+1)

def outputs (u : Ultrafilter ℕ) (x p m : ℕ → ℕ) :=
  insert (N u (after x p m)) {z | ∃ a,N u a=z ∧ ∀ᶠ i in u,a i∣current x p m i}

theorem countable (s : Sample u x V H K p) (miss : ∀ i,¬Squarefree (x i))
    (f : ℕ → Offset u V) :
    ∃ T : Set (U u),T.Finite ∧ ∀ i,N u (current x p (f i).val)∈cl (seed s.top x p ∪ T) →
      outputs u x p (f i).val ⊆ (cl (seed s.top x p ∪ T) : Set (U u)) := by
  obtain ⟨m,d,r⟩ := dominate s.top (r:=fun i => (f i).val) (fun i => (f i).property)
  obtain ⟨A,B,h,a⟩ := scale s d
  have b : ∀ᶠ i in u,0< origin x p i ∧ origin x p i≤ level A B i^7 := by
    filter_upwards [h.window] with i e
    simpa only [origin,level,add_zero] using
      And.intro (lt_trans zero_lt_one (s.chain.gt (p i))) (e.cap 0 (Nat.zero_le _))
  obtain ⟨_,w⟩ := SigmaOrchid.space h.top miss 7
  have g := SigmaSequence.seed h.top b
  rw [h.base s.top] at g
  obtain ⟨T,_,_,e⟩ := w _ (by simpa [seed] using g : SigmaSequence.Fuel h.top (seed s.top x p) 7)
  refine ⟨T,T.finite_toSet,?_⟩
  intro i j
  have z := h.mark s ((r i).and a |>.mono fun _ q => q.1.trans q.2)
  obtain ⟨v,y⟩ := SigmaOrchid.forward e z j
  rintro _ (rfl|⟨c,rfl,t⟩)
  · exact y
  exact v c t

#print axioms seed
#print axioms current
#print axioms after
#print axioms outputs
#print axioms countable
end
end SigmaIris
