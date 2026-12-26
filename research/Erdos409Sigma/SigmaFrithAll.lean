import SigmaLagoonAll
import SigmaSoundingAll

/-! Below seventh-power growth, a nonterminating unitary orbit produces fresh prime triples with arbitrarily small monomial costs. -/

/- Replace the narrow band hypothesis by a bound on the product of the three primes. -/

namespace SigmaFrith
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaHeavy (Balanced Simple Rough)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}
open SigmaSail (Shape Power)
open SigmaSupercubic (step_formula)

def Split (M a q r y b : ℕ) :=
  SigmaCargo.Pair 8 M q a r y b ∧ M< a ∧ a%12=1 ∧ q%3=2 ∧ r%3=2

structure Row (M n t a q r y b : ℕ) : Prop where
  pa : a.Prime
  pq : q.Prime
  pr : r=1 ∨ r.Prime
  input : n=a*(q*r)^2
  output : t=b*y^2
  path : (r=1 ∧ SigmaCargo.Cell 8 M q a 1 y b) ∨ Power M n a q r y b ∨ Split M a q r y b

def Possible (M n t : ℕ) := ∃ a q r y b,Row M n t a q r y b

lemma adjacent (s : Chain x) (m : 256≤ M) (c : x i≤ M^7)
    (h : Shape M B (x i)) (e : Shape M B (x (i+1))) :
    Possible M (x i) (x (i+1)) := by
  have v : 3*x i≤ M^8 := by
    rw [show (8:ℕ)=7+1 from rfl,pow_succ']
    exact Nat.mul_le_mul (by omega) c
  have j : x i≤ M^8 := (Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans v
  obtain ⟨b,y,o,p,d,t⟩ := SigmaTrio.witness e.1 e.2
  rcases h with ⟨r,⟨a,q,g,k,n,_,f⟩|h⟩
  · have cp := (Nat.coprime_primes g k).mpr n
    have w := r q k.one_lt (by rw [f];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
    rw [f] at j
    refine ⟨a,q,1,y,b,g,k,.inl rfl,by rwa [mul_one],t,.inl ⟨rfl,?_⟩⟩
    exact ⟨by omega,m,k,g,p,o,n.symm,w,d,one_pos,by rwa [one_mul],
      by rw [←t,s.edge,f,step_formula g k cp,one_mul]⟩
  rcases SigmaTrio.divide h with u|⟨a,q,u⟩
  · obtain ⟨a,q,r,pq,hq,hr,e,f,g,u,j,z,l,_,k,_,w,_,n⟩ := u
    have c₀ := SigmaSail.square pq hq hr e f g n s t
    rw [n] at v
    exact ⟨a,q,r,y,b,pq,hq,.inr hr,n,t,.inr (.inr
      ⟨⟨by omega,m,hq,pq,hr,p,o,e.symm,f.symm,g.symm,k,w,d,v,c₀⟩,l,u,j,z⟩)⟩
  have g := u.high
  have co : q.Coprime (2^2) :=
    (u.base.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd (by decide : 0<2) f).not_gt
      (by omega))).pow_right _
  rw [u.eq] at j
  refine ⟨a,q,q,y,b,u.top,u.base,.inr u.base,u.eq.trans (by ring),t,.inr (.inl ?_)⟩
  exact ⟨rfl,u.eq,u.base,u.top,(Nat.coprime_primes u.base u.top).mpr u.diff.symm,
    g,co,j,p,d,o,by rw [←t];exact u.next s⟩

#print axioms adjacent

end
end SigmaFrith

/- A lost transition over a terminal field necessarily comes from three new primes. -/

namespace SigmaFrith
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField hiding normal
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open SigmaOrchid (End)
open SigmaZinnia (finite copies dimension)
open SigmaDahlia (transport)
variable {β γ ε : ℝ}
open SigmaSounding (Bundle Covers shapes)
open SigmaReef (Triples Single Full)
open SigmaFerry (Fresh)
open SigmaSail (Power All)
open SigmaCargo (normal one)
variable {M q r₀ X Y R Q F G : ℕ → ℕ} {J : IntermediateField ℚ (U u)}

lemma all (g : ∀ᶠ i in u,Row (V i) (X i) (Y i) (a i) (q i) (R i) (F i) (b i))
    (h : N u a∈J) (k : N u q∈J) (j : N u R∈J) : All u J X := by
  have t := (All.single k (g.mono fun _ e => .inr e.pq)).mul
    (All.single j (g.mono fun _ e => e.pr))
  have m := (All.single h (g.mono fun _ e => .inr e.pa)).mul (t.mul t)
  intro p z
  exact m p ((z.and g).mono fun _ e => by simpa only [e.2.input,sq] using e.1)

lemma propagate (h : End l ε J) (e : ε≤1)
    (g : ∀ᶠ i in u,Row (V i) (X i) (Y i) (a i) (q i) (R i) (F i) (b i))
    (w : N u X∈J.acl)
    (m : ¬(All u J.acl X ∧ N u Y∈J.acl)) :
    (∀ᶠ i in u,Split (V i) (a i) (q i) (R i) (F i) (b i)) ∧ Fresh J a q R := by
  rw [N_eq (g.mono fun _ e => e.output),SigmaRank.eval_state] at m
  have v : normal u q a R∈J.acl := by
    rw [N_eq (g.mono fun _ e => e.input)] at w
    simpa only [normal,sq,N_mul] using w
  rcases Ultrafilter.eventually_or.mp (g.mono fun _ e => e.path) with r|r
  · have j : N u R=1 := (N_eq (S:=fun _ => 1) (r.mono fun _ k => k.1)).trans (one _)
    rw [normal,j,mul_one] at v
    have k : Single u 8 V q a (fun _ => 1) F b := r.mono fun _ k => k.2
    have u₀ : N u (fun _ => 1)∈J.acl := by rw [SigmaCargo.one];exact one_mem _
    have t : N u q∈J.acl := by
      by_contra z
      exact h.full e (SigmaReef.single l k v u₀ z)
    have i := J.acl.div_mem v (pow_mem t 2)
    have nz : N u q≠0 := SigmaPlace.prime_nz (g.mono fun _ z => z.pq)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ nz)] at i
    exfalso
    refine m ⟨all g i t (by rw [j];exact one_mem _),?_⟩
    rw [SigmaCargo.advance (L:=id) (V:=V) k,SigmaCargo.out]
    exact sub_mem (mul_mem (mul_mem u₀ (add_mem i (one_mem _)))
      (add_mem (add_mem (pow_mem t _) t) (one_mem _))) (one_mem _)
  rcases Ultrafilter.eventually_or.mp r with k|k
  · have j := SigmaSail.power k
    rw [N_eq (k.mono fun _ e => e.eq),N_mul,SigmaWake.N_pow] at w
    have d : N u q∈J.acl := by
      by_contra z
      exact h.full e (j.full l w z)
    have i := J.acl.div_mem w (pow_mem d 4)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ j.qnz)] at i
    exact (m ⟨all g i d (by rw [N_eq (k.mono fun _ e => e.double)];exact d),j.out i d⟩).elim
  have p : Triples u 8 V q a R F b := k.mono fun _ z => z.1
  refine ⟨k,(SigmaReef.dichotomy l p v (h.full e) (h.extra e)).resolve_left ?_⟩
  rintro ⟨i,d,c⟩
  refine m ⟨all g i d c,?_⟩
  rw [←(SigmaLagoon.step p).eq,SigmaContact.output,SigmaContact.G,SigmaContact.G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

#print axioms all
#print axioms propagate

end
end SigmaFrith

/- All polynomial-height samples stay broad after a subpower translation and after projection. -/

namespace SigmaFrith
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField hiding normal
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open SigmaOrchid (End)
open SigmaZinnia (finite copies dimension)
open SigmaDahlia (transport)
variable {β γ ε : ℝ}
open SigmaSounding (Bundle Covers shapes)
open SigmaReef (Triples Single Full)
open SigmaFerry (Fresh)
open SigmaSail (Power All)
open SigmaCargo (normal one)
variable {M q r₀ X Y R Q F G : ℕ → ℕ} {J : IntermediateField ℚ (U u)}

open SigmaTables (Broad)
variable {P : ℕ → ℕ}

lemma possible (s : Sample u x V H K p) (r : Dash u V m) :
    ∀ᶠ i in u,Possible (V i) (current x p m i) (after x p m i) := by
  filter_upwards [shapes s r,shapes s (r.succ s.top),s.walk r,
    s.top.eventually (eventually_ge_atTop 256)] with i a b c d
  apply adjacent (i:=p i+m i) s.chain d c.2 a
  rw [add_assoc];exact b

lemma wide (s : Sample u x V H K p) (r : Dash u V m) : Broad u V (current x p m) := by
  refine SigmaGaps.broad s.full (SigmaRange.base u V) s.top (.of_forall fun _ => le_rfl)
    (r.small s.top) (P:=fun _ => True) (.of_forall fun _ => trivial) ?_
  intro i j _ _ a b c
  apply s.inject _ _ a
  have e := s.chain.inc.injective c
  omega

lemma lift (s : Sample u x V H K p) (r : Dash u V m) (l : Tendsto g v u)
    (e : V ∘ g=W) :
    (∀ᶠ i in v,Possible (W i) ((current x p m ∘ g) i) ((after x p m ∘ g) i)) ∧
    Broad v W (current x p m ∘ g) ∧
    (∀ᶠ i in v,(current x p m ∘ g) i≤ W i^7) := by
  subst W
  exact ⟨l.eventually (possible s r),fun k D t => l.eventually (wide s r k D t),
    l.eventually ((s.walk r).mono fun _ z => z.2)⟩

lemma lost (l : Tendsto g v u) (e : pull l (N u (current x p m))∈E)
    (j : N u b ∈ outputs u x p m) (z : pull l (N u b)∉E) :
    N v (current x p m ∘ g)∈E ∧
      ¬(All v E (current x p m ∘ g) ∧ N v (after x p m ∘ g)∈E) := by
  have t₀ (q : ℕ → ℕ) : pull l (N u q)=N v (q ∘ g) := pull_at l q
  rw [←t₀]
  refine ⟨e,?_⟩
  rintro ⟨f,d⟩
  apply z
  rcases j with h|⟨a,t,w⟩
  · rw [h,t₀];exact d
  rw [←t,t₀]
  exact f _ (l.eventually w)

#print axioms possible
#print axioms wide
#print axioms lift
#print axioms lost

end
end SigmaFrith

/- At every desired precision one sees three independent new factors inside the same sampled orbit. -/

namespace SigmaFrith
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField hiding normal
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open SigmaOrchid (End)
open SigmaZinnia (finite copies dimension)
open SigmaDahlia (transport)
variable {β γ ε : ℝ}
open SigmaSounding (Bundle Covers shapes)
open SigmaReef (Triples Single Full)
open SigmaFerry (Fresh)
open SigmaSail (Power All)
open SigmaCargo (normal one)
variable {M q r₀ X Y R Q F G : ℕ → ℕ} {J : IntermediateField ℚ (U u)}

open SigmaTables (Broad)
variable {P : ℕ → ℕ}

structure Rare (u : Ultrafilter ℕ) (x V P a q R F b : ℕ → ℕ) : Prop where
  spread : Broad u V (origin x P)
  split : ∀ᶠ i in u,Split (V i) (a i) (q i) (R i) (F i) (b i)
  input : ∀ᶠ i in u,origin x P i=a i*(q i*R i)^2
  step : ∀ᶠ i in u,x (P i+1)=b i*F i^2
  cap : ∀ᶠ i in u,origin x P i≤ V i^7

lemma extract (s : Sample u x V H K p) (t : Dash u V m)
    (l : Tendsto g v u) (e : V ∘ g=W) (h : End L ε E) (k : ε≤1)
    (a₀ : pull l (N u (current x p m))∈E.acl)
    (m₀ : N u b∈outputs u x p m) (w : pull l (N u b)∉E.acl) :
    ∃ a q R F b,Rare v x W ((fun i => p i + m i) ∘ g) a q R F b ∧ Fresh E a q R := by
  obtain ⟨h₀,d,c⟩ := lift s t l e
  obtain ⟨u₀,u₁⟩ := lost l a₀ m₀ w
  let X := current x p m ∘ g
  let Y := after x p m ∘ g
  choose! a q R F b t using fun i (h : Possible (W i) (X i) (Y i)) =>
    (show ∃ a q R F b,Row (W i) (X i) (Y i) a q R F b from h)
  have r : ∀ᶠ i in v,Row (W i) (X i) (Y i) (a i) (q i) (R i) (F i) (b i) :=
    h₀.mono fun i z => t i z
  obtain ⟨v,f⟩ := propagate h k r u₀ u₁
  exact ⟨a,q,R,F,b,⟨d,v,r.mono fun _ j => j.input,r.mono fun _ j => j.output,c⟩,f⟩

theorem scarce (s : Sample u x V H K p) (b : Bundle s.top x p f y D v t)
    (a : 0<ε) (w : ε≤1) :
    ∃ (o : Choice t) (i : ℕ) (E : IntermediateField ℚ (U v)) (a q R F b₀ : ℕ → ℕ),
      End (s.top.comp b.samples.head) ε E ∧
      Rare v x (V ∘ first t) ((fun j => p j+(f i).val j) ∘ index t o) a q R F b₀ ∧
      Fresh E a q R := by
  obtain ⟨E,h,m₀⟩ := b.scarce s a w
  unfold Covers at m₀
  push Not at m₀
  obtain ⟨o,i,k,j⟩ := m₀
  obtain ⟨a,q,R,F,b,v,f⟩ :=
    extract s (m:=(f i).val) (f i).property (b.samples.projects o) (funext (b.samples.scale o))
      h w k (b.seq.shows i) j
  exact ⟨o,i,E,a,q,R,F,b,h,v,f⟩

#print axioms extract
#print axioms scarce

end
end SigmaFrith

/- Every missed triple gives a logarithmic derivation with a moving slope and a small monomial correction. -/

namespace SigmaFrith
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField hiding normal
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open SigmaOrchid (End)
open SigmaZinnia (finite copies dimension)
open SigmaDahlia (transport)
variable {β γ ε : ℝ}
open SigmaSounding (Bundle Covers shapes)
open SigmaReef (Triples Single Full)
open SigmaFerry (Fresh)
open SigmaSail (Power All)
open SigmaCargo (normal one)
variable {M q r₀ X Y R Q F G : ℕ → ℕ} {J : IntermediateField ℚ (U u)}
open SigmaQuota (line slope Wins exchange moves monomial)
open SigmaEcho (Motion Control Low)
open SigmaEstuary (Packet spanCost)
open SigmaLagoon (Universal)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {P : ℕ → ℕ} {C : ℝ}

structure Drift (_l : Tendsto V u atTop) (ε : ℝ) (J : IntermediateField ℚ (U u))
    (a q R F : ℕ → ℕ) (D : Derivation ℚ (U u) (U u)) : Prop where
  fixes : ∀ t∈J,D t=0
  motion : Motion (line J (N u q)).toSubfield D (slope D R) a q R F
  active : D (slope D R)≠0
  low : Low u V ε (slope D R)
  control : Control V ε (line J (N u q)).toSubfield D

def Correction (V : ℕ → ℕ) (C ε : ℝ) (J : IntermediateField ℚ (U u)) (q R : ℕ → ℕ) :=
  ∃ m n : ℤ,m.natAbs≤ spanCost 8 ∧ n.natAbs≤ spanCost 8 ∧ (m≠0 ∨ n≠0) ∧
    ∃ x : U u,x≠0 ∧ x∉J.acl ∧ line J x=line J (N u q) ∧
      monomial (N u q) (N u R) m n/x∈J.acl ∧
      ∀ᶠ i in u,height (x.rep i) ≤ C*(ε*rate V i)

theorem Rare.drift (r : Rare u x V P a q R F b) (h : End l ε J) (k : Fresh J a q R)
    (j : Universal 8 u V C) (p : 0<ε) (e : ε<1) :
    (∃ D,Drift l ε J a q R F D) ∧ Correction V C ε J q R := by
  have t : Triples u 8 V q a R F b := r.split.mono fun _ z => z.1
  have g := SigmaLagoon.step t
  obtain ⟨D,f,d⟩ := k.normalize
  have w := g.row k f d
  have v : ¬Wins V (line J (N u q)) D ε :=
    fun z => h.quiet e.le ⟨g.short l,w.qnz,p.le,D,f,d,z.earns⟩
  have i : ∀ z∈line J (N u q),D z∈line J (N u q) :=
    fun _ v => SigmaQuota.stable f w.norm v
  have m : Motion (line J (N u q)).toSubfield D (slope D R) a q R F :=
    ⟨w.ma,w.mq,w.mr,(line J (N u q)).div_mem (i _ w.mr) w.mr,
      (SigmaFerry.direction w f k.fr k.fa).2,w.motion,w.norm,w.derive,
      SigmaEcho.zero_at g.py g.eq,w.vanish l e g.py g.high g.bn g.eq v,
      i,w.localize l e g.py g.high v⟩
  have z : D (slope D R)≠0 := fun t => v (g.stationary l k w f t e)
  refine ⟨⟨D,f,m,z,w.slope_low v,w.control v p.le⟩,?_⟩
  have y := SigmaLagoon.packet g (r.split.mono fun _ z => z.2.1.le) (SigmaLagoon.cap t)
  obtain ⟨i,n,il,nl,c,x₀,mx,nx,b₀,y₀⟩ :=
    j.2 ε p _ _ _ _ _ _ _ y m (w.control v p.le) (w.slope_low v)
  have dx : D x₀≠0 := by
    intro u
    rw [u] at b₀
    obtain ⟨_,z₀⟩ := SigmaQuota.rational_of_zero c ((mul_eq_zero.mp b₀.symm).resolve_right nx)
    apply z
    rw [z₀]
    exact f _ (J.algebraMap_mem (-(i:ℚ)/n))
  have j₀ := moves f dx
  refine ⟨i,n,il,nl,c,x₀,nx,j₀,exchange (x:=N _ q) mx j₀,?_,y₀⟩
  apply SigmaPitch.descent D f (w.norm.trans_ne w.qnz) _ (w.corrected nx b₀)
  exact div_mem (mul_mem (zpow_mem w.mq _) (zpow_mem w.mr _)) mx

#print axioms Rare.drift

end
end SigmaFrith

/- A necessary condition for failure of any fixed growth exponent below seven on the unitary branch. -/

namespace SigmaFrith
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField hiding normal
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open SigmaOrchid (End)
open SigmaZinnia (finite copies dimension)
open SigmaDahlia (transport)
variable {β γ ε : ℝ}
open SigmaSounding (Bundle Covers shapes)
open SigmaReef (Triples Single Full)
open SigmaFerry (Fresh)
open SigmaSail (Power All)
open SigmaCargo (normal one)
variable {M q r₀ X Y R Q F G : ℕ → ℕ} {J : IntermediateField ℚ (U u)}
open SigmaQuota (line slope Wins exchange moves monomial)
open SigmaEcho (Motion Control Low)
open SigmaEstuary (Packet spanCost)
open SigmaLagoon (Universal)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {P : ℕ → ℕ} {C : ℝ}

open SigmaVojta.Orbit (Chain)
open SigmaCondor (orbit Unitary)

def Obstruction (x : ℕ → ℕ) :=
  ∃ (u : Ultrafilter ℕ) (V : ℕ → ℕ) (l : Tendsto V u atTop) (C : ℝ),1≤ C ∧
    ∀ ε : ℝ,0<ε → ε<1 → ∃ (P a q R F b : ℕ → ℕ) (J : IntermediateField ℚ (U u))
      (D : Derivation ℚ (U u) (U u)),Rare u x V P a q R F b ∧ Fresh J a q R ∧
      End l ε J ∧ Drift l ε J a q R F D ∧ Correction V C ε J q R

theorem necessary (s : Chain x) (p : 0< d) (r : SigmaMarsh.Returns x d) : Obstruction x := by
  obtain ⟨u,V,H,K,p,s⟩ := SigmaMarsh.sample s p r
  obtain ⟨f,y,D,v,t,b⟩ := SigmaSounding.bundle s
  have l := s.top.comp b.samples.head
  obtain ⟨C,j⟩ := SigmaLagoon.universal 8 l
  refine ⟨v,_,l,C,(by norm_num : (1:ℝ)≤((8:ℕ):ℝ)+1).trans j.1,?_⟩
  intro ε r e
  obtain ⟨o,i,E,a,q,R,F,b₀,h,y,k⟩ := scarce s b r e.le
  obtain ⟨⟨D,m⟩,c⟩ := y.drift h k j r e
  exact ⟨_,a,q,R,F,b₀,E,D,y,k,h,m,c⟩

theorem seventh {n : ℕ} (h : 1< n) (w : Unitary n) :
    (∃ i : ℕ,Squarefree (orbit n i)) ∨
    (∀ d : ℕ,0< d → ∃ T : ℕ,∀ j≥ T,j^(7*d-1)< orbit n j^d) ∨ Obstruction (orbit n) := by
  apply or_iff_not_imp_left.mpr
  intro m
  push Not at m
  apply or_iff_not_imp_left.mpr
  intro r
  push Not at r
  obtain ⟨d,p,t⟩ := r
  exact necessary (SigmaCondor.chain h w m) p t

#print axioms necessary
#print axioms seventh

end
end SigmaFrith
