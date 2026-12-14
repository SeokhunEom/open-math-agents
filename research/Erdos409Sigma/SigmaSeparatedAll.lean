import SigmaReturnsAll
import SigmaSkipCurveAll

/-! The two divisors come from the first and third squared bases. Their coprimality is the only residue condition needed. -/

namespace SigmaSeparated
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run Frame total Record)
open SigmaArms (Plane)
open SigmaGridCurve (Curve Hit)
open SigmaRigidPaths (OnAny Single Seen Matches)
open Polynomial

variable {N u v n h k a b c d e f x y z q r s t : ℕ}
variable {V T : Finset ℕ} {D : Finset Plane} {J : Finset (ℕ × ℕ)}
variable {Q A : ℕ → ℕ} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

lemma middle (n : 2≤ N) (w : Step N q a r b) (g : Step N r b z c)
    (l : z.Coprime (phi q)) : SigmaSkipCurve.Pair N (phi q) (z^2) r b := by
  have p := g.dst.qp.pos
  have x := w.src.lq
  have k := g.dst.lq
  have t : N^2≤ phi q :=
    (Nat.pow_le_pow_left x.le 2).trans (by unfold phi;omega)
  have u := SigmaReturns.distinct g n
  refine ⟨by omega,by unfold phi;omega,pow_pos p _,?_,l.symm.pow_right 2,w.dst.lq,
    w.dst.ap.pos,w.dst.cap,?_,?_,?_⟩
  · rw [show N^4=N^2*N^2 by ring]
    exact Nat.mul_le_mul t (Nat.pow_le_pow_left k.le 2)
  · rw [SigmaSplitModuli.up,w.eq]
    exact Nat.dvd_mul_left _ _
  · have e := g.eq
    unfold phi at e
    rw [show SigmaRank.nextVal r b=c*z^2 by unfold SigmaRank.nextVal;nlinarith only [e]]
    exact Nat.dvd_mul_left _ _
  have h : z.Coprime b := g.dst.qp.coprime_iff_not_dvd.mpr
    (fun d => u ((Nat.prime_dvd_prime_iff_eq g.dst.qp g.src.ap).mp d))
  exact (h.mul_right g.unit_b.2.symm).pow_left 2

lemma recover (w : Step N q a r b) (g : Step N r b z c)
    (t : Step N q d r e) (j : Step N r e z f) (l : z.Coprime (phi q)) : a=d := by
  have y : c ≡ f [MOD 1] := by rw [Nat.ModEq];omega
  have m := Link.back (show Link r z b c from g.eq) (show Link r z e f from j.eq)
    y (by simpa using g.unit_b.2.symm.pow_left 2)
  rw [one_mul] at m
  have p := Link.back (show Link q r a b from w.eq) (show Link q r d e from t.eq)
    m ((l.pow_left 2).mul_left (w.unit_b.2.symm.pow_left 2))
  have h : N^5< z^2*r^2*q^2 := by
    have e : N^5≤ N^6 := Nat.pow_le_pow_right w.src.scale (by decide)
    apply e.trans_lt
    rw [show N^6=N^2*N^2*N^2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left g.dst.lq (by decide))
        (Nat.pow_lt_pow_left w.dst.lq (by decide))) (Nat.pow_lt_pow_left w.src.lq (by decide))
  exact p.eq_of_lt_of_lt (Nat.lt_of_mul_lt_mul_right (w.src.cap.trans_lt h))
    (Nat.lt_of_mul_lt_mul_right (t.src.cap.trans_lt h))

lemma decode (N q z : ℕ) (l : z.Coprime (phi q)) :
    ∃ get : ℕ → ℕ × ℕ, ∀ a r b c, Step N q a r b → Step N r b z c → get r=(q,a) := by
  have h (r : ℕ) : ∃ p : ℕ × ℕ, ∀ a b c, Step N q a r b → Step N r b z c → p=(q,a) := by
    by_cases e : ∃ a b c, Step N q a r b ∧ Step N r b z c
    · obtain ⟨a,b,c,w,g⟩ := e
      exact ⟨(q,a),fun _ _ _ t j => Prod.ext rfl (recover w g t j l)⟩
    exact ⟨(0,0),fun a b c t j => (e ⟨a,b,c,t,j⟩).elim⟩
  choose get f using h
  exact ⟨get,fun a r b c => f r a b c⟩

#print axioms middle
#print axioms recover
#print axioms decode
end
end SigmaSeparated

/-! Along a rigid path the next base is a nonconstant polynomial of degree at most two in the original parameter. -/

namespace SigmaSeparated
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run Frame total Record)
open SigmaArms (Plane)
open SigmaGridCurve (Curve Hit)
open SigmaRigidPaths (OnAny Single Seen Matches)
open Polynomial

variable {N u v n h k a b c d e f x y z q r s t : ℕ}
variable {V T : Finset ℕ} {D : Finset Plane} {J : Finset (ℕ × ℕ)}
variable {Q A : ℕ → ℕ} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

lemma degree (w : Matches N 3 Z Q A) : 0<(Z 1).1.natDegree ∧ (Z 1).1.natDegree≤2 := by
  refine ⟨(w.1.active 0 (by decide)).1,?_⟩
  have e := w.1.degrees 1 (by decide)
  rcases w.2.1.types with f|f
  · have t := f.1
    unfold total at t e
    omega
  have t := f.1
  unfold total at t e
  omega

def pick (Z : ℕ → Frame) (t : ℕ) := ((Z 0).1.eval (t:ℚ)).num.natAbs

def samples (N z : ℕ) (Z : ℕ → Frame) :=
  (range (N^2+1)).filter fun t => ∃ Q A,Matches N 3 Z Q A ∧ Q 1=z ∧ t=min (Q 0) (A 0)

lemma samples_le (N z : ℕ) (Z : ℕ → Frame) : (samples N z Z).card≤2 := by
  rcases (samples N z Z).eq_empty_or_nonempty with e|⟨i,l⟩
  · simp [e]
  obtain ⟨Q,A,w,_,_⟩ := (mem_filter.mp l).2
  have d := degree w
  let F : ℚ[X] := (Z 1).1-C (z:ℚ)
  have eq : F.natDegree=(Z 1).1.natDegree := natDegree_sub_C
  have nz : F≠0 := by
    intro h
    rw [h,natDegree_zero] at eq
    omega
  apply le_trans _ (eq.le.trans d.2)
  apply SigmaTurning.roots _ F (fun t : ℕ => (t:ℚ)) nz _ Nat.cast_injective.injOn
  intro t ht
  obtain ⟨U,V,v,e,rfl⟩ := (mem_filter.mp ht).2
  rw [show F=(Z 1).1-C (z:ℚ) from rfl,eval_sub,eval_C,(v.1.fits 1 (by decide)).1,e,sub_self]

def outputs (N z : ℕ) (L : Finset (ℕ → Frame)) :=
  L.biUnion fun Z => (samples N z Z).image (pick Z)

lemma outputs_le (N z : ℕ) (L : Finset (ℕ → Frame)) :
    (outputs N z L).card≤ L.card*2 :=
  card_biUnion_le_card_mul _ _ _ (fun Z _ => card_image_le.trans (samples_le N z Z))

lemma outputs_mem (p : Seen N 3 L Q A) (v : Q 1=z) : Q 0∈outputs N z L := by
  obtain ⟨Z,l,w⟩ := p
  have b := SigmaReturns.row (w.1.run.row 0 (by decide))
  refine mem_biUnion.mpr ⟨Z,l,mem_image.mpr ⟨min (Q 0) (A 0),?_,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((min_le_left _ _).trans b.base)),
      Q,A,w,v,rfl⟩
  rw [pick,(w.1.fits 0 (by decide)).1]
  simp

#print axioms degree
#print axioms samples_le
#print axioms outputs_le
#print axioms outputs_mem
end
end SigmaSeparated

/-! Decode each ordinary middle pair and each of the two exceptional orientations into a set of starting pairs. -/

namespace SigmaSeparated
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run Frame total Record)
open SigmaArms (Plane)
open SigmaGridCurve (Curve Hit)
open SigmaRigidPaths (OnAny Single Seen Matches)
open Polynomial

variable {N u v n h k a b c d e f x y z q r s t : ℕ}
variable {V T : Finset ℕ} {D : Finset Plane} {J : Finset (ℕ × ℕ)}
variable {Q A : ℕ → ℕ} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

def Starts (N q z : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ Q A, Run N 4 Q A → Q 0=q → Q 2=z → (Q 0,A 0)∈S

lemma combine (n : 2≤ N) (l : z.Coprime (phi q))
    (m : ∀ r b,SigmaSkipCurve.Pair N (phi q) (z^2) r b → OnAny D r b)
    (w : Single N 3 D V J L) :
    ∃ S : Finset (ℕ × ℕ),
      S.card≤ J.card+(L.card*2+V.card*(1+env N^2)) ∧ Starts N q z S := by
  obtain ⟨get,e⟩ := decode N q z l
  choose F f g using qa N q
  let R := V.biUnion fun i => insert (get i) (F i)
  let E := (outputs N z L).image get
  let I := J.image fun p => get p.1
  refine ⟨I∪(E∪R),?_,?_⟩
  · have h : R.card≤ V.card*(1+env N^2) := by
      apply card_biUnion_le_card_mul
      intro i _
      exact (card_insert_le _ _).trans (by have := f i;omega)
    apply (card_union_le _ _).trans
    exact Nat.add_le_add card_image_le ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (outputs_le ..)) h))
  intro Q A p h v
  have u : Step N q (A 0) (Q 1) (A 1) := h ▸ SigmaReturns.step p (by decide : 0<4)
  have j : Step N (Q 1) (A 1) z (A 2) := by
    rw [←v]
    exact SigmaReturns.step p (by decide : 1<4)
  have t := m _ _ (middle n u j l)
  have k := e _ _ _ _ u j
  rw [h]
  rcases w _ _ (p.part (by decide : 1+3≤4)) t with h0|h1|h2
  · exact mem_union_left _ (mem_image.mpr ⟨(Q 1,A 1),h0,k⟩)
  · apply mem_union_right
    apply mem_union_right
    have y : min (Q 1) (A 1)∈V := h1
    rcases le_total (Q 1) (A 1) with d|d
    · rw [min_eq_left d] at y
      exact mem_biUnion.mpr ⟨_,y,mem_insert.mpr (.inl k.symm)⟩
    rw [min_eq_right d] at y
    exact mem_biUnion.mpr ⟨_,y,mem_insert.mpr (.inr (g _ _ _ u))⟩
  exact mem_union_right _ (mem_union_left _
    (mem_image.mpr ⟨Q 1,outputs_mem h2 v,k⟩))

#print axioms combine
end
end SigmaSeparated

/-! The number of starting pairs has a uniform power saving with two prescribed bases separated by one unknown row. -/

namespace SigmaSeparated
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run Frame total Record)
open SigmaArms (Plane)
open SigmaGridCurve (Curve Hit)
open SigmaRigidPaths (OnAny Single Seen Matches)
open Polynomial

variable {N u v n h k a b c d e f x y z q r s t : ℕ}
variable {V T : Finset ℕ} {D : Finset Plane} {J : Finset (ℕ × ℕ)}
variable {Q A : ℕ → ℕ} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

lemma add_cost (p : 0< N) (c : 4^96≤ N) (h : (2*n)^48≤ N)
    (d : D.card^192≤ N) (a : V.card≤ D.card*(2*n))
    (b : J.card^48≤ N^47) (e : L.card^48≤ N)
    (g : (13*env N^2)^48≤ N) {S : Finset (ℕ × ℕ)}
    (r : S.card≤ J.card+(L.card*2+V.card*(1+env N^2))) :
    S.card^96≤ N^95 := by
  let f := V.card*(1+env N^2)
  have u : V.card^48≤ N*N := by
    apply (Nat.pow_le_pow_left a _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul (SigmaReturns.reduce (by decide) (by decide) d) h
  have v : f^48≤ N^47 := by
    have o := env_one p
    rw [show f=V.card*(1+env N^2) from rfl,mul_pow]
    apply (Nat.mul_le_mul u ((Nat.pow_le_pow_left (show 1+env N^2≤13*env N^2 by omega) 48).trans g)).trans
    rw [show N*N*N=N^3 by ring]
    exact Nat.pow_le_pow_right p (by decide)
  let m := max J.card (max L.card f)
  have z : m^48≤ N^47 := by
    unfold m
    rcases le_total J.card (max L.card f) with t|t
    · rw [max_eq_right t]
      rcases le_total L.card f with k|k
      · rwa [max_eq_right k]
      rw [max_eq_left k]
      exact e.trans (Nat.le_self_pow (by decide) _)
    rwa [max_eq_left t]
  have y : S.card≤4*m := by unfold m f;omega
  apply (Nat.pow_le_pow_left y 96).trans
  rw [mul_pow,show m^96=(m^48)^2 by rw [←pow_mul]]
  apply (Nat.mul_le_mul c (Nat.pow_le_pow_left z 2)).trans
  rw [←pow_mul,←pow_succ']

theorem bound :
    ∀ᶠ N : ℕ in atTop, ∀ q z : ℕ,z.Coprime (phi q) →
      ∃ S : Finset (ℕ × ℕ), S.card^96≤ N^95 ∧ Starts N q z S := by
  obtain ⟨n,g⟩ := SigmaSkipCurve.cover 192 (by decide)
  obtain ⟨T,f⟩ := slow 48 (by decide)
  filter_upwards [g,SigmaRigidPaths.family 3 16 n (by decide) (by decide),
    eventually_ge_atTop T,eventually_ge_atTop (4^96),eventually_ge_atTop ((2*n)^48),
    eventually_ge_atTop 2] with N x y t l h p
  intro q z w
  obtain ⟨D,d,a,m⟩ := x (phi q) (z^2)
  obtain ⟨V,J,L,u,v,e,r,_⟩ := y D d a
  obtain ⟨S,b,k⟩ := combine (D:=D) p w m r
  exact ⟨S,add_cost (by omega) l h d u v e (f N t) b,k⟩

#print axioms add_cost
#print axioms bound
end
end SigmaSeparated

/-! A sparse list of base pairs at distance two gives a sparse list of starts and of signed first differences. -/

namespace SigmaSeparated
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaTurning (Run Frame total Record)
open SigmaArms (Plane)
open SigmaGridCurve (Curve Hit)
open SigmaRigidPaths (OnAny Single Seen Matches)
open Polynomial

variable {N u v n h k a b c d e f x y z q r s t : ℕ}
variable {V T : Finset ℕ} {D : Finset Plane} {J : Finset (ℕ × ℕ)}
variable {Q A : ℕ → ℕ} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

theorem many :
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset (ℕ × ℕ), B.card^192≤ N →
      ∃ S : Finset (ℕ × ℕ), S.card^192≤ N^191 ∧
      ∀ q z, (q,z)∈B → z.Coprime (phi q) → Starts N q z S := by
  filter_upwards [bound] with N g
  intro B u
  have h (p : ℕ × ℕ) : ∃ T : Finset (ℕ × ℕ), T.card^96≤ N^95 ∧
      (p.2.Coprime (phi p.1) → Starts N p.1 p.2 T) := by
    by_cases c : p.2.Coprime (phi p.1)
    · obtain ⟨T,t,d⟩ := g _ _ c
      exact ⟨T,t,fun _ => d⟩
    exact ⟨∅,by simp,fun i => (c i).elim⟩
  choose D d f using h
  refine ⟨B.biUnion D,?_,?_⟩
  · rcases B.eq_empty_or_nonempty with rfl|v
    · simp
    obtain ⟨p,_,m⟩ := exists_max_image B (fun p => (D p).card) v
    apply (Nat.pow_le_pow_left (card_biUnion_le_card_mul _ _ _ m) _).trans
    rw [mul_pow,show (D p).card^192=((D p).card^96)^2 by rw [←pow_mul]]
    apply (Nat.mul_le_mul u (Nat.pow_le_pow_left (d p) 2)).trans
    rw [←pow_mul,←pow_succ']
  intro q z p c Q A r x y
  exact mem_biUnion.mpr ⟨_,p,f _ c _ _ r x y⟩

theorem signed :
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset (ℕ × ℕ), B.card^192≤ N →
      ∃ E : Finset (ℤ × ℤ), E.card^192≤ N^191 ∧
      ∀ H Q A,Run N H Q A → ∀ i,i+4≤ H → (Q i,Q (i+2))∈B → Q (i+2)%3=2 →
        ((Q (i+1):ℤ)-Q i,(A (i+1):ℤ)-A i)∈E := by
  filter_upwards [many] with N h
  intro B b
  obtain ⟨S,d,f⟩ := h B b
  obtain ⟨E,e,w⟩ := SigmaAtlas.exceptional S
  refine ⟨E,(Nat.pow_le_pow_left e _).trans d,?_⟩
  intro H Q A r i u p t
  have y := r.row (i+2) (by omega)
  have c : (Q (i+2)).Coprime (phi (Q i)) := SigmaShape.disjoint y.primeQ t _
  have g := f _ _ p c _ _ (r.part u) rfl rfl
  have x := r.row (i+1) (by omega)
  exact w _ _ _ _ g x.primeQ x.primeA (r.step i (by omega))

#print axioms many
#print axioms signed
end
end SigmaSeparated
