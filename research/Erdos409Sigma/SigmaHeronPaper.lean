import SigmaVioletPaper
import SigmaSwanPaper
import SigmaHawkPaper
import SigmaCranePaper
import SigmaPinIsolation

/-! A common split test separates a single square from two and matches either choice. -/

/-! Separate the denominator threshold and the cutoff for rational ratios. -/

namespace SigmaHeron
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}

abbrev depth (k : ℕ) := 4*SigmaTiny.order k
def low (m : ℕ) (V : ℕ → ℕ) := fun i => width m V i^2

lemma large (k : ℕ) : 16≤ depth k := by unfold depth SigmaTiny.order;omega

lemma listed (u : Ultrafilter ℕ) (V : ℕ → ℕ) (m : ℕ) :
    Small u V plain (low m V) := table u V plain fun n _ => (Nat.nthRoot m n)^2

lemma grows (l : Tendsto V u atTop) (p : 16≤ m) : Tendsto (low m V) u atTop :=
  tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 2≠0) _)
    (SigmaPackBox.wide l (by omega : m≠0))

lemma upper (p : 16≤ m) (V : ℕ → ℕ) (i : ℕ) : low m V i^8≤ V i := by
  unfold low width
  rw [←pow_mul]
  by_cases h : Nat.nthRoot m (V i)=0
  · simp [h]
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) p).trans
    (Nat.pow_nthRoot_le (.inl (by omega)))

lemma adjust (l : Tendsto V u atTop) (p : 16≤ m) :
    ∀ᶠ i in u,width (2*m) V i^3≤ low m V i := by
  filter_upwards [(SigmaPackBox.wide l (by omega : 2*m≠0)).eventually
    (eventually_ge_atTop 1)] with i b
  have h : width (2*m) V i^2≤ width m V i := by
    apply (Nat.le_nthRoot_iff (by omega : m≠0)).mpr
    rw [←pow_mul]
    exact Nat.pow_nthRoot_le (.inl (by omega))
  exact (Nat.pow_le_pow_right b (by decide : 3≤2*2)).trans (by
    rw [pow_mul];exact Nat.pow_le_pow_left h 2)

#print axioms large
#print axioms listed
#print axioms grows
#print axioms upper
#print axioms adjust
end
end SigmaHeron

/-! A common test machine with enough room to clear three denominators. -/

namespace SigmaHeron
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]

structure Plan (l : Tendsto V u atTop) (x p : ℕ → ℕ) (T : Set (U u))
    (k m : ℕ) (Z : I → U u) (C : ℕ → Machine I d) : Prop where
  frame : Frame l x p T k Z
  size : 16≤ m
  isolated : Isolated l (width m V) (field l T : Set (U u))
  source : SigmaForecast.Source l (box V) (2*m) Z
  setup : Setup l (box V) (2*m) Z C

omit [Fintype I] in
lemma independent (h : Frame l x p T k Z) : LinearIndependent (constants l) Z := by
  let E := (Tables l).toIntermediateField (K:=constants l) (fun t => t.2.2)
  have g : LinearIndependent E Z := h.free
  apply g.restrict_scalars
  simp_rw [Algebra.smul_def,mul_one]
  exact (algebraMap (constants l) E).injective

omit [Fintype I] in
lemma isolate (h : Frame l x p T k Z) :
    Isolated l (width (depth k) V) (field l T : Set (U u)) := by
  intro z e y
  apply h.isolated _ e
  filter_upwards [y] with i g
  have b : width (depth k) V i≤ width (SigmaTiny.order k) V i := by
    apply (Nat.le_nthRoot_iff (by unfold SigmaTiny.order;omega : SigmaTiny.order k≠0)).mpr
    by_cases a : width (depth k) V i=0
    · rw [a,zero_pow (by unfold SigmaTiny.order;omega : SigmaTiny.order k≠0)]
      exact Nat.zero_le _
    apply (Nat.pow_le_pow_right (Nat.pos_of_ne_zero a)
      (show SigmaTiny.order k≤ depth k by unfold depth;omega)).trans
    exact Nat.pow_nthRoot_le (.inl (by have := large k;omega))
  obtain ⟨a,d,t,v,q,w,f⟩ := g
  exact ⟨a,d,t,v.trans (Nat.pow_le_pow_left b _),q,w.trans (Nat.pow_le_pow_left b _),f⟩

theorem plan (h : Frame l x p T k Z) :
    ∃ d,∃ C : ℕ → Machine I d,Plan l x p T k (depth k) Z C := by
  have s : SigmaForecast.Source l (box V) (2*depth k) Z :=
    ⟨independent h,fun i => (h.src.inside (h.holds i)).2.bounded l,
      by have := large k;omega,.of_forall fun _ => le_rfl⟩
  obtain ⟨d,C,w⟩ := SigmaForecast.setup l s.li h.low s.size s.nz s.high h.unit
    (table u V plain fun n _ => n^5)
  exact ⟨d,C,h,large k,isolate h,s,w⟩

#print axioms independent
#print axioms isolate
#print axioms plan
end
end SigmaHeron

/-! Read natural coordinates, and identify listed vectors by their values. -/

namespace SigmaHeron
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]

abbrev val (Z : I → U u) (A : ℕ → Vec I) := form (lift u A) Z

def Reads (_l : Tendsto V u atTop) (Z : I → U u) (A : ℕ → Vec I) (a : ℕ → ℕ) :=
  Small u V plain A ∧ val Z A=N u a

lemma lift_val (Z : I → U u) (A : ℕ → Vec I) :
    liftQ u (fun i => form (A i) (sample Z i))=val Z A := by
  rw [←SigmaProbes.form_lift,SigmaProbes.lift_sample]

lemma read_iff : val Z A=N u a ↔ ∀ᶠ i in u,form (A i) (sample Z i)=a i := by
  rw [←lift_val,N,mk_eq_mk]

lemma Reads.atPoint (s : Reads l Z A a) : ∀ᶠ i in u,form (A i) (sample Z i)=a i :=
  read_iff.mp s.2

lemma vector_eq (h : LinearIndependent (Tables l) Z) (s : Small u V plain A)
    (t : Small u V plain B) (e : val Z A=val Z B) : ∀ᶠ i in u,A i=B i := by
  have r := SigmaProbes.determined h (SigmaProbes.tables l s) (SigmaProbes.tables l t) e
  have y (j : I) : ∀ᶠ i in u,A i j=B i j := mk_eq_mk.mp (congrFun r j)
  exact (eventually_all.mpr y).mono fun _ g => funext g

lemma Plan.descend (h : Plan l x p T k m Z C) (e : Reads l Z A a)
    (s : SigmaBox.Natural u V (N u a)) : N u a∈span l Z := by
  have t := s.bounded l
  rw [←e.2] at t ⊢
  exact h.source.descend e.1 t

lemma offer (t : N u a∈span l Z) : ∃ A,Reads l Z A a := by
  obtain ⟨c,w⟩ := SigmaProbes.expand (l:=l) (Z:=Z) t
  exact ⟨_,SigmaProbes.listed c,by rw [val,SigmaProbes.lift_sample,w]⟩

#print axioms lift_val
#print axioms read_iff
#print axioms Reads.atPoint
#print axioms vector_eq
#print axioms Plan.descend
#print axioms offer
end
end SigmaHeron

/-! Test a proposed product or a square divisor using the same cubic relations. -/

namespace SigmaHeron
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]

def Link {R : Type} [CommRing R] (o b r t a : I → R) :=
  tensor b r t - tensor a o o

omit [Fintype I] in
lemma link_lift (o X Y H A : ℕ → Vec I) :
    Link (lift u o) (lift u X) (lift u Y) (lift u H) (lift u A)=
      lift u (fun i => Link (o i) (X i) (Y i) (H i) (A i)) := by
  funext j
  simp only [SigmaProbes.lift,Link,tensor,Pi.sub_apply,←map_mul,←map_sub]
  rfl

lemma Plan.cube (h : Plan l x p T k m Z C) {E : ℕ → Vec I}
    (b : Small u V plain B) (c : Small u V plain D) (e : Small u V plain E)
    (a : Small u V plain A) :
    (∀ᶠ i in u,(C i).laws (Link (C i).one (B i) (D i) (E i) (A i))) ↔
      val Z B*val Z D*val Z E=val Z A := by
  have y := h.setup.valid.2 _ (((h.setup.listed.map Machine.one).pair
    ((b.pair c).pair (e.pair a))).map fun z =>
      Link z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
  rw [←y,←link_lift]
  simp only [Link,SigmaProbes.form_sub,SigmaProbes.product,h.setup.one,mul_one,sub_eq_zero,val]

def ProdOK (c : Machine I d) (a b r : Vec I) :=
  c.laws (SigmaSwan.product c.one a b r)

lemma Plan.product (h : Plan l x p T k m Z C)
    (a : Small u V plain A) (b : Small u V plain B) (c : Small u V plain D) :
    (∀ᶠ i in u,ProdOK (C i) (A i) (B i) (D i)) ↔ val Z B*val Z D=val Z A := by
  have y := h.cube b c (h.setup.listed.map Machine.one) a
  unfold val at y
  rw [h.setup.one,mul_one] at y
  exact y

def Square (c : Machine I d) (a : Vec I) (e : Duo I) :=
  c.laws (Link c.one e.1 e.2 e.2 a)

lemma Plan.square (h : Plan l x p T k m Z C)
    (a : Small u V plain A) (b : Small u V plain e) :
    (∀ᶠ i in u,Square (C i) (A i) (e i)) ↔
      (state Z e).1*(state Z e).2^2=val Z A := by
  rw [sq,←mul_assoc]
  exact h.cube (b.map Prod.fst) (b.map Prod.snd) (b.map Prod.snd) a

#print axioms link_lift
#print axioms Plan.cube
#print axioms Plan.product
#print axioms Plan.square
end
end SigmaHeron

/-! All listed representations of a large divisor pass the numerical and direction tests. -/

namespace SigmaHeron
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]

lemma Plan.rows (h : Plan l x p T k m Z C) (s : Reads l Z A a)
    (y : SigmaBox.Natural u V (N u a)) :
    (∀ᶠ i in u,(C i).ok (A i)) ∧
    (N u a∉constants l → ∀ᶠ i in u,SigmaProbes.Fresh (C i).one (A i)) := by
  obtain ⟨c,t⟩ := SigmaProbes.expand (l:=l) (Z:=Z) (h.descend s y)
  have v : val Z (sample (SigmaProbes.coords l c))=N u a := by
    rw [val,SigmaProbes.lift_sample,t]
  have b := vector_eq h.frame.free s.1 (SigmaProbes.listed c) (s.2.trans v.symm)
  have e := h.setup.enough c (t.symm ▸ SigmaPin.low y)
  refine ⟨(e.and b).mono fun _ w => w.2.symm ▸ w.1,?_⟩
  intro n
  have g := (SigmaProbes.fresh_read (fun i => (C i).one)
    (sample (SigmaProbes.coords l c))).mp (by
      rw [SigmaProbes.lift_sample]
      exact SigmaProbes.fresh_out l _ _ h.setup.scalar (fun i => (c i).property) h.setup.one
        (by rwa [t]))
  filter_upwards [b,g] with i f w
  rwa [f]

lemma Plan.screen (h : Plan l x p T k m Z C) (s : Reads l Z A a)
    (y : SigmaBox.Natural u V (N u a)) (t : ∀ᶠ i in u,low m V i< a i) :
    ∀ᶠ i in u,Screen (low m V i) (C i).one (A i) :=
  SigmaPin.passed h.frame.free s.1 (h.setup.listed.map Machine.one)
    h.setup.one s.2 (h.rows s y).2 t

lemma Plan.bounded (h : Plan l x p T k m Z C) :
    ∀ᶠ i in u,SigmaMinor.Bounded (V i^5) (sample Z i) := by
  filter_upwards [eventually_all.mpr h.frame.low] with i t
  intro j
  obtain ⟨a,b,y⟩ := t j
  refine ⟨a,by rw [Int.natAbs_natCast];exact b,?_⟩
  rw [Int.cast_natCast]
  exact y

#print axioms Plan.rows
#print axioms Plan.screen
#print axioms Plan.bounded
end
end SigmaHeron

/-! A proposed split has small denominators and a root outside the narrow range. -/

namespace SigmaHeron
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]

def Cut (L : ℕ) (c : Machine I d) (D : Vec I) (g : Duo I) :=
  c.ok g.1 ∧ c.ok g.2 ∧ Screen L c.one g.2 ∧ Square c D g

structure Trial (u : Ultrafilter ℕ) (V : ℕ → ℕ) (m : ℕ) (T : Set (U u))
    (Z : I → U u) (g : ℕ → Duo I) : Prop where
  listed : Small u V plain g
  inside : (state Z g).2∈T
  fst : ∀ᶠ i in u,((state Z g).1.rep i).den ≤ width (2*m) V i
  snd : ∀ᶠ i in u,((state Z g).2.rep i).den ≤ width (2*m) V i
  large : ¬Narrow u (width m V) (state Z g).2

lemma Plan.trial (h : Plan l x p T k m Z C) (a : Small u V plain A)
    (b : Small u V plain e) (v : ∀ᶠ i in u,Cut (low m V i) (C i) (A i) (e i)) :
    Trial u V m (field l T : Set (U u)) Z e ∧
      (state Z e).1*(state Z e).2^2=val Z A := by
  have y := h.source.good h.setup (b.map Prod.fst) (v.mono fun _ t => t.1)
  have w := h.source.good h.setup (b.map Prod.snd) (v.mono fun _ t => t.2.1)
  have j := h.frame.inside w.1
  refine ⟨⟨b,j,SigmaPin.den y.2,SigmaPin.den w.2,?_⟩,
    (h.square a b).mp (v.mono fun _ t => t.2.2.2)⟩
  have g : Eligible l (width m V) (state Z e).2 := by
    have c := v.mono fun _ t => t.2.2.1
    unfold Screen at c
    rcases Ultrafilter.eventually_or.mp c with r|r
    · exact .inl (h.source.out h.setup (b.map Prod.snd) r)
    exact .inr (SigmaPin.large h.setup.one r)
  exact g.large h.isolated j

#print axioms Plan.trial
end
end SigmaHeron

/-! Two successive trials must consume the two actual square roots in some order. -/

namespace SigmaHeron
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]

omit [Fintype I] in
lemma at_rep {X Y W : U u} (h : X*(Y*W)^2=N u a*N u q^2) :
    ∀ᶠ i in u,X.rep i*(Y.rep i*W.rep i)^2=(a i:ℚ)*q i^2 := by
  rw [←mk_rep X,←mk_rep Y,←mk_rep W,N,N,←map_mul,←map_pow,←map_mul,←map_pow,←map_mul] at h
  exact mk_eq_mk.mp h

lemma Trial.two (s : Trial u V m T Z e) (t : Trial u V m T Z f)
    (h : (state Z e).1*(state Z e).2^2=N u a*N u (fun i => q i*r i)^2)
    (i : (state Z f).1*(state Z f).2^2=(state Z e).1)
    (b : 16≤ m) (l : Tendsto V u atTop)
    (v : ∀ᶠ i in u,(a i).Prime ∧ (q i).Prime ∧ (r i).Prime) :
    Narrow u (width m V) ((state Z e).2/N u q) ∨
      Narrow u (width m V) ((state Z e).2/N u r) := by
  have w : (state Z f).1*((state Z e).2*(state Z f).2)^2=
      N u a*N u (fun i => q i*r i)^2 := by rw [←h,←i];ring
  change Narrow u (width m V) ((state Z e).2/SigmaGenericPair.variableAt u q) ∨
    Narrow u (width m V) ((state Z e).2/SigmaGenericPair.variableAt u r)
  rw [SigmaPin.narrow (SigmaPin.division (q:=q)),SigmaPin.narrow (SigmaPin.division (q:=r)),
    ←Ultrafilter.eventually_or]
  filter_upwards [at_rep w,t.fst,s.snd,t.snd,adjust l b,Ultrafilter.eventually_not.mpr s.large,
    Ultrafilter.eventually_not.mpr t.large,v] with i h d e g j n o p
  exact SigmaHawk.pair p.1 p.2.1 p.2.2 h d e g j n o

lemma Trial.one (s : Trial u V m T Z e) (t : Trial u V m T Z f)
    (h : (state Z e).1*(state Z e).2^2=N u a*N u q^2)
    (i : (state Z f).1*(state Z f).2^2=(state Z e).1)
    (b : 16≤ m) (l : Tendsto V u atTop)
    (v : ∀ᶠ i in u,(a i).Prime ∧ (q i).Prime) : False := by
  have w : (state Z f).1*((state Z e).2*(state Z f).2)^2=N u a*N u q^2 :=
    by rw [←h,←i];ring
  suffices ∀ᶠ _ in (u : Filter ℕ),False from this.exists.choose_spec
  filter_upwards [at_rep w,t.fst,s.snd,t.snd,adjust l b,Ultrafilter.eventually_not.mpr s.large,
    Ultrafilter.eventually_not.mpr t.large,v] with i h d e g j n o p
  exact SigmaHawk.single p.1 p.2 h d e g j n o

#print axioms at_rep
#print axioms Trial.two
#print axioms Trial.one
end
end SigmaHeron

/-! A narrow quotient of root values produces a safe ratio on the two coefficient pairs. -/

namespace SigmaHeron
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]

def Actual (l : Tendsto V u atTop) (Z : I → U u) (e : ℕ → Duo I) (a q : ℕ → ℕ) :=
  Reads l Z (fun i => (e i).1) a ∧ Reads l Z (fun i => (e i).2) q

lemma Actual.listed (s : Actual l Z e a q) : Small u V plain e := s.1.1.pair s.2.1

lemma Actual.eval (s : Actual l Z e a q) :
    (state Z e).1*(state Z e).2^2=N u a*N u q^2 := congrArg₂ (fun x y => x*y^2) s.1.2 s.2.2

lemma Trial.matching (s : Trial u V m (field l T : Set (U u)) Z g)
    (h : Plan l x p T k m Z C) (w : Actual l Z f a q) (b : N u q∈field l T)
    (i : (state Z g).1*(state Z g).2^2=N u a*N u q^2)
    (v : ∀ᶠ i in u,(q i).Prime) (y : Narrow u (width m V) ((state Z g).2/N u q)) :
    ∀ᶠ i in u,∃ t,SigmaIndex.Ratio (low m V i) (f i) (g i) t := by
  have q₀ : N u q ≠ 0 := SigmaPin.prime_ne v
  let t := (state Z g).2/N u q
  have e : (state Z g).2=t*N u q := (div_mul_cancel₀ _ q₀).symm
  have c : N u a=t^2*(state Z g).1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 q₀)
    rw [←i,e]
    ring
  have r : SigmaPin.Relates Z l m g f :=
    ⟨t,h.isolated _ (div_mem s.inside b) y,y,e.trans (congrArg (t*·) w.2.2.symm),
      w.1.2.trans c⟩
  exact (r.matching h.frame.free s.listed w.listed).mono fun _ h => h.ratio le_rfl

lemma Trial.solitary (s : Trial u V m T Z g)
    (h : (state Z g).1*(state Z g).2^2=N u a*N u q^2)
    (b : 16≤ m) (l : Tendsto V u atTop)
    (v : ∀ᶠ i in u,(a i).Prime ∧ (q i).Prime) :
    Narrow u (width m V) ((state Z g).2/N u q) := by
  have w : ∀ᶠ i in u,width (2*m) V i≤ width m V i := by
    filter_upwards [adjust l b] with i e
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    by_cases p : width (2*m) V i=0
    · simp [p]
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero p) (by decide : 2≤3)).trans e
  exact (SigmaPin.pin h (v.mono fun _ a => a.1) (v.mono fun _ a => a.2)
    (s.fst.and w |>.mono fun _ a => a.1.trans a.2)
    (s.snd.and w |>.mono fun _ a => a.1.trans a.2)).resolve_left s.large

#print axioms Actual.listed
#print axioms Actual.eval
#print axioms Trial.matching
#print axioms Trial.solitary
end
end SigmaHeron
