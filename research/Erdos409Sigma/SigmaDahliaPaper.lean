import SigmaPeonyPaper
import SigmaTablesDisjoint
import SigmaSequenceOrdered
import SigmaSequenceSupports

/-! A sequence of independent outputs over table constants. -/

/-! Original sample fibres are finite and all outputs have bounded logarithmic height. -/

namespace SigmaDahlia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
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

lemma bounded (s : Sample u x V H K p) : SigmaPeony.Bounded u V := by
  refine ⟨{i | x (p i)≤ V i^7},Ultrafilter.mem_coe.mp (s.runs.mono fun _ e => e.height.2),?_⟩
  intro n
  let Y := {i | x (p i)≤ V i^7 ∧ V i=n}
  have e (i : Y) : p i.val< n^7+1 := by
    have g := i.property.1
    rw [i.property.2] at g
    have a := s.chain.inc.id_le (p i.val)
    exact Nat.lt_succ_of_le (a.trans g)
  let f : Y → Fin (n^7+1) := fun i => ⟨_,e i⟩
  have b : Function.Injective f := by
    intro a b t
    exact Subtype.ext (s.inject _ _ (a.property.2.trans b.property.2.symm) (congrArg Fin.val t))
  exact Set.finite_coe_iff.mp (Finite.of_injective f b)

lemma size (s : Sample u x V H K p) (j : Offset u V) :
    ∀ᶠ i in u,0< current x p j.val i ∧ current x p j.val i≤ V i^7 ∧
      after x p j.val i≤ V i^7 := by
  obtain ⟨A,B,v,b⟩ := SigmaIris.scale s (m:=j.val) j.property
  filter_upwards [v.window,b] with i t e
  have h := t.large
  have w : (A i^B i)^7≤ V i^7 :=
    Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by omega : 0< A i)
      (Nat.le_add_right (B i) 3)).trans t.floor) _
  refine ⟨lt_trans zero_lt_one (s.chain.gt _),(t.cap _ (by omega)).trans w,?_⟩
  rw [after,add_assoc]
  exact (t.cap _ (by omega)).trans w

lemma output (s : Sample u x V H K p) (e : z∈outputs u x p j.val) :
    ∃ a : ℕ → ℕ,N u a=z ∧ ∀ᶠ i in u,a i≤ V i^7 := by
  rcases e with rfl|⟨a,rfl,h⟩
  · exact ⟨_,rfl,(size s j).mono fun _ h => h.2.2⟩
  exact ⟨a,rfl,(h.and (size s j)).mono fun _ v =>
    (Nat.le_of_dvd v.2.1 v.1).trans v.2.2.1⟩

#print axioms bounded
#print axioms size
#print axioms output
end
end SigmaDahlia

/-! Failure of finite generation produces a sequence of outputs successively transcendental over table constants. -/

namespace SigmaDahlia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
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
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}

def history (u : Ultrafilter ℕ) (x p : ℕ → ℕ) (y : ℕ → ℕ → ℕ) (i : ℕ) : Set (U u) :=
  insert (N u (origin x p)) ((N u ∘ y) '' Set.Iio i)

structure Sequence (l : Tendsto V u atTop) (x p : ℕ → ℕ)
    (f : ℕ → Offset u V) (y : ℕ → ℕ → ℕ) : Prop where
  start : ∀ i,N u (current x p (f i).val)∈field l (history u x p y i)
  shows : ∀ i,N u (y i)∈outputs u x p (f i).val
  cost : ∀ i,∀ᶠ j in u,y i j≤ V j^7
  fresh : ∀ i,N u (y i)∉field l (history u x p y i)

def Capture (l : Tendsto V u atTop) (x p : ℕ → ℕ) :=
  ∃ T : Set (U u),T.Finite ∧ N u (origin x p)∈field l T ∧ ∀ i : Offset u V,
    N u (current x p i.val)∈field l T → outputs u x p i.val ⊆ (field l T : Set (U u))

lemma obstruction (s : Sample u x V H K p) (h : ¬Capture s.top x p) :
    ∃ f y,Sequence s.top x p f y := by
  let r := N u (origin x p)
  let Q := {T : Set (U u) // T.Finite ∧ r∈T}
  have bad (T : Q) : ∃ (i : Offset u V) (a : ℕ → ℕ),
      N u (current x p i.val)∈field s.top T.val ∧ N u a∈outputs u x p i.val ∧
      (∀ᶠ j in u,a j≤ V j^7) ∧ N u a∉field s.top T.val := by
    by_contra! t
    refine h ⟨T.val,T.property.1,le_acl _ (subset_adjoin _ _ T.property.2),?_⟩
    intro i k z b
    obtain ⟨a,rfl,e⟩ := output (j:=i) s b
    exact t i a k b e
  choose m a w using bad
  let t : ℕ → Q := Nat.rec ⟨{r},Set.finite_singleton _,Set.mem_singleton _⟩
    fun _ B => ⟨insert (N u (a B)) B.val,B.property.1.insert _,.inr B.property.2⟩
  let y := a ∘ t
  have g (i : ℕ) : history u x p y i = (t i).val := by
    induction i with
    | zero =>
      have o : Set.Iio (0 : ℕ)=∅ := by ext; simp
      simp only [history,o,Set.image_empty]
      change insert r ∅=({r} : Set (U u))
      simp
    | succ i ih =>
      have o : Set.Iio (i+1)=insert i (Set.Iio i) := by
        ext a
        simp only [Set.mem_Iio,Set.mem_insert_iff]
        omega
      unfold history at ih
      rw [history,o,Set.image_insert_eq,Set.insert_comm,ih]
      rfl
  exact ⟨m ∘ t,y,fun i => by rw [g];exact (w (t i)).1,
    fun i => (w (t i)).2.1,fun i => (w (t i)).2.2.1,fun i => by rw [g];exact (w (t i)).2.2.2⟩

#print axioms history
#print axioms Sequence
#print axioms Capture
#print axioms obstruction
end
end SigmaDahlia

/-! The successive outputs remain independent over the lookup field, with finite nested supports for the input relations. -/

namespace SigmaDahlia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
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
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}

theorem Sequence.free (b : Sequence l x p f y) (k : ℕ) :
    AlgebraicIndependent (lookup l plain) (SigmaTables.coords u (part y k)) := by
  refine SigmaTables.arbitrary (l:=l) (z:=SigmaTables.coords u (part y k)) ?_ ?_
  swap
  · intro i
    exact SigmaDouble.nat_small (a:=y i.val) (k:=7) l (b.cost i.val)
  let g := SigmaTables.coords u (part y k)
  have t (s : Finset (Fin k)) : AlgebraicIndepOn (constants l) g (s : Set (Fin k)) := by
    induction s using Finset.induction_on_max with
    | empty =>
      rw [Finset.coe_empty]
      unfold AlgebraicIndepOn
      exact algebraicIndependent_empty_type
    | insert i s h ih =>
      rw [Finset.coe_insert]
      apply ih.insert
      intro a
      have d : g '' (s : Set (Fin k))⊆history u x p y i.val := by
        rintro _ ⟨j,z,rfl⟩
        exact .inr ⟨j.val,h j z,rfl⟩
      exact b.fresh i.val (acl_mono (adjoin.mono (constants l) _ _ d)
        (mem_acl.mpr (isAlgebraic_adjoin_iff.mpr a)))
  apply AlgebraicIndepOn.univ.mp
  simpa only [Finset.coe_univ] using t univ

lemma Sequence.support (b : Sequence l x p f y) :
    ∃ D : ℕ → Set (U u),(∀ i,(D i).Finite) ∧ Monotone D ∧ (∀ i,D i⊆constants l) ∧
      ∀ i,N u (current x p (f i).val)∈cl (D i ∪ history u x p y i) := by
  have e (i : ℕ) : N u (current x p (f i).val)∈
      cl ((constants l : Set (U u)) ∪ history u x p y i) :=
    mem_acl.mpr ((SigmaBracketBound.base_iff (K:=SigmaTables.constantField l)).mp
      (mem_acl.mp (b.start i)))
  choose Z t d m using fun i => SigmaSequence.witness (e i)
  let D (i : ℕ) := ⋃ j ∈ Set.Iic i,Z j
  refine ⟨D,fun i => (Set.finite_Iic i).biUnion (fun j _ => t j),
    fun i j h => Set.biUnion_subset_biUnion_left (Set.Iic_subset_Iic.mpr h),
    fun i => Set.iUnion_subset fun j => Set.iUnion_subset fun _ => d j,?_⟩
  intro i
  have k : Z i ⊆ D i := Set.subset_biUnion_of_mem (Set.mem_Iic.mpr le_rfl)
  exact acl_mono (adjoin.mono ℚ _ _ (Set.union_subset_union_left _ k)) (m i)

#print axioms Sequence.free
#print axioms Sequence.support
end
end SigmaDahlia

/-! Choose an adaptive scale and one common refinement for the entire purported infinite sequence. -/

namespace SigmaDahlia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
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
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
open SigmaOrchid (Marked)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}

lemma listed (a : Scale u x V p A B) (l : Tendsto V u atTop) :
    Small u V plain (level A B) := by
  have b : Dash u V B := (fromSlow l (SigmaReach.logs 6)).mono
    (a.window.mono fun _ h => h.index.le)
  have e := ((SigmaRange.base u V).pair (b.small l)).map
    (fun t => SigmaIris.radius t.2 t.1 ^ t.2)
  exact e.congr (.of_forall fun i => (congrArg (fun z => z^B i) (a.root i)).symm)

structure Bundle (l : Tendsto V u atTop) (x p A B : ℕ → ℕ) (f : ℕ → Offset u V)
    (y : ℕ → ℕ → ℕ) (D : ℕ → Set (U u)) (v : Ultrafilter ℕ) (t : ℕ → SigmaTri.Sample)
    : Prop where
  seq : Sequence l x p f y
  scale : Scale u x V p A B
  reach : ∀ i,∀ᶠ j in u,(f i).val j≤ A j
  inputs : Data l (level A B) D y
  samples : Rows u v V (level A B) D y t
  prior : ∀ i,N u (current x p (f i).val)∈cl (D i ∪ history u x p y i)

theorem bundle (s : Sample u x V H K p) (b : Sequence s.top x p f y) :
    ∃ A B D v t,Bundle s.top x p A B f y D v t := by
  obtain ⟨m,d,r⟩ := dominate s.top (r:=fun i => (f i).val) (fun i => (f i).property)
  obtain ⟨A,B,g,h⟩ := SigmaIris.scale s d
  obtain ⟨D,e,k,w,q⟩ := b.support
  have a : Data s.top (level A B) D y := ⟨bounded s,listed g s.top,e,k,w,b.free⟩
  obtain ⟨v,t,u⟩ := a.rows
  exact ⟨A,B,D,v,t,b,g,fun i => ((r i).and h).mono fun _ j => j.1.trans j.2,a,u,q⟩

#print axioms listed
#print axioms Bundle
#print axioms bundle
end
end SigmaDahlia

/-! Marked rows pull back to every selector, with the common scale unchanged. -/

namespace SigmaDahlia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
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
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
open SigmaOrchid (Marked)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
open SigmaMyrtle (key push)
open SigmaOrchid (Closed forward)

lemma project (e : Tendsto g v u) : v.map g=u := by
  apply Ultrafilter.coe_injective
  rw [Ultrafilter.coe_map]
  exact u.unique e

lemma transfer (e : Tendsto g v u) (t : Marked u x W a b) :
    Marked v x (W ∘ g) (a ∘ g) (b ∘ g) := by
  obtain ⟨a₁,q,r,y,b₁,h,j⟩ := t
  refine ⟨a₁ ∘ g,q ∘ g,r ∘ g,y ∘ g,b₁ ∘ g,e.eventually h,?_⟩
  intro c
  have z : SigmaQuota.Cells (v.map g) W a₁ q r y b₁ := push.mpr c
  rw [project e] at z
  obtain ⟨H,K,p,d,m⟩ := j z
  refine ⟨H ∘ g,K ∘ g,p ∘ g,
    ⟨d.chain,d.top.comp e,?_,d.long.comp e,d.tight.comp e,e.eventually d.scale,
    e.eventually d.runs⟩,e.eventually m⟩
  change SigmaDense.Full (v.map (key W p ∘ g)) SigmaGaps.first
  rw [← Ultrafilter.map_map,project e]
  exact d.full

lemma Bundle.mark (s : Sample u x V H K p) (b : Bundle s.top x p A B f y D v t)
    (q : Choice t) (i : ℕ) :
    Marked v x (level A B ∘ first t) (current x p (f i).val ∘ index t q)
      (after x p (f i).val ∘ index t q) := by
  have a : level A B ∘ index t q=level A B ∘ first t := funext (b.samples.scale q)
  rw [← a]
  exact transfer (b.samples.projects q) (b.scale.mark s (b.reach i))

#print axioms project
#print axioms transfer
#print axioms Bundle.mark
end
end SigmaDahlia

/-! Each selector reproduces all earlier output choices in a closed field with the common labels. -/

namespace SigmaDahlia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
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
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
open SigmaOrchid (Marked)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
open SigmaMyrtle (key push)
open SigmaOrchid (Closed forward)
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}

lemma transport (φ : U u →+* U v) (h : z∈cl S) (c : E.acl=E)
    (e : ∀ y∈S,φ y∈E) : φ z∈E := by
  have w : φ z∈cl (φ.toRatAlgHom '' S) := by
    rw [cl,← adjoin_map]
    exact (map_mem_acl φ.toRatAlgHom).mpr h
  have t : adjoin ℚ (φ.toRatAlgHom '' S) ≤ E := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨y,g,rfl⟩
    exact e y g
  exact c.le (acl_mono t w)

lemma recover (e : Tendsto g v u) (m : Marked v x W (a ∘ g) (b ∘ g))
    (c : Closed L x E) (w : pull e (N u a)∈E)
    (h : z∈insert (N u b) {z | ∃ y,N u y=z ∧ ∀ᶠ i in u,y i∣a i}) : pull e z∈E := by
  have t (q : ℕ → ℕ) : pull e (N u q)=N v (q ∘ g) := pull_at e q
  rw [t] at w
  obtain ⟨p,o⟩ := forward c m w
  rcases h with rfl|⟨y,rfl,j⟩
  · rwa [t]
  rw [t]
  exact p _ (e.eventually j)

lemma Bundle.inside (s : Sample u x V H K p) (b : Bundle s.top x p A B f y D v t)
    (q : Choice t) (c : Closed (b.scale.top.comp b.samples.head) x E)
    (d : ∀ z∈D k,pull b.samples.head z∈E)
    (w : pull (b.samples.projects q) (N u (origin x p))∈E) :
    ∀ i< k,pull (b.samples.projects q) (N u (y i))∈E := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro u
    apply recover (b.samples.projects q) (b.mark s q i) c _ (b.seq.shows i)
    apply transport _ (b.prior i) c.acl
    rintro _ (z|rfl|⟨j,h,rfl⟩)
    · rw [b.samples.same b.inputs.mono q z]
      exact d _ (b.inputs.mono u.le z)
    · exact w
    exact ih j h (lt_trans h u)

#print axioms transport
#print axioms recover
#print axioms Bundle.inside
end
end SigmaDahlia
