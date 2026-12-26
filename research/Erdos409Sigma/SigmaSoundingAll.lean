import SigmaMarshAll
import SigmaCondorPaper

/-! A deficit below exponent seven forces a missed output at every positive credit threshold. -/

/- All subpower offsets are classified at one fixed threshold and their entire divisor lists have bounded size. -/

namespace SigmaSounding
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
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


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)

lemma start (s : Sample u x V H K p) :
    ∀ᶠ i in u,0 < origin x p i ∧ origin x p i ≤ V i^7 := by
  filter_upwards [s.walk (SigmaRange.const s.top 0)] with i e
  exact ⟨lt_trans zero_lt_one (s.chain.gt _),by simpa using e.2⟩

lemma bounded (s : Sample u x V H K p) : SigmaPeony.Bounded u V := by
  refine ⟨{i | x (p i)≤ V i^7},Ultrafilter.mem_coe.mp ((start s).mono fun _ e => e.2),?_⟩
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
  have d : Dash u V j.val := j.property
  filter_upwards [s.walk d,s.walk (d.succ s.top)] with i t h
  refine ⟨lt_trans zero_lt_one (s.chain.gt _),t.2,?_⟩
  rw [after,add_assoc];exact h.2

lemma shapes (s : Sample u x V H K p) (t : Dash u V m) :
    ∀ᶠ i in u,Shape (V i) (V i^7) (current x p m i) := by
  filter_upwards [s.walk t,s.walk (t.succ s.top),s.top.eventually (eventually_ge_atTop 3)] with i a b v
  refine ⟨a.1,SigmaHeavy.classify (x:=x) (i:=p i+m i) s.chain v a.1 ?_ a.2
    (a.2.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 4)))⟩
  rw [add_assoc];exact b.1

lemma output (s : Sample u x V H K p) (e : z∈outputs u x p j.val) :
    ∃ a : ℕ → ℕ,N u a=z ∧ ∀ᶠ i in u,a i≤ V i^7 := by
  rcases e with rfl|⟨a,rfl,h⟩
  · exact ⟨_,rfl,(size s j).mono fun _ h => h.2.2⟩
  exact ⟨a,rfl,(h.and (size s j)).mono fun _ v =>
    (Nat.le_of_dvd v.2.1 v.1).trans v.2.2.1⟩

#print axioms start
#print axioms bounded
#print axioms size
#print axioms shapes
#print axioms output

end
end SigmaSounding

/- A finite closed field would give a prediction system on the full subpower window. -/

namespace SigmaSounding
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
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


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)

open SigmaViolet (Source)
open SigmaEagle (Prediction prepare)
open SigmaFalcon (Engine)
open SigmaForecast (Duo)
open SigmaRobin (Window)

theorem source (s : Sample u x V H K p) (h : Capture s.top x p) :
    ∃ T,Source (SigmaRoute.top (by decide : 0< 2) s.top) x p T := by
  have a : 0<2 := by decide
  obtain ⟨T,t,b,c⟩ := h
  refine ⟨T,t,(SigmaRoute.field_power a s.top).mpr b,?_,?_⟩
  · intro j h z e
    exact (SigmaRoute.field_power a s.top).mpr
      (c ⟨j.val,(SigmaRoute.short a).mp j.property⟩ ((SigmaRoute.field_power a s.top).mp h) e)
  intro j z e
  obtain ⟨f,rfl,g⟩ := output s
    (j:=⟨j.val,(SigmaRoute.short a).mp j.property⟩) e
  refine ⟨f,?_,rfl⟩
  filter_upwards [g,s.top.eventually (eventually_ge_atTop 1)] with i h b
  change f i≤(V i^2)^5
  rw [←pow_mul]
  exact h.trans (Nat.pow_le_pow_right b (by decide))

lemma window (s : Sample u x V H K p) {m : ℕ} (d : 16≤ m) :
    Window u (power 2 V) x p m := by
  have a : 0<2 := by decide
  refine ⟨s.chain,?_,?_⟩
  · intro j
    refine ⟨current x p j.val,?_,rfl⟩
    have z := size s ⟨j.val,(SigmaRoute.short a).mp j.property⟩
    filter_upwards [z,s.top.eventually (eventually_ge_atTop 1)] with i t b
    change current x p j.val i≤(V i^2)^5
    rw [←pow_mul]
    exact t.2.1.trans (Nat.pow_le_pow_right b (by decide))
  intro j
  filter_upwards [shapes s ((SigmaRoute.short a).mp j.property),
    s.top.eventually (eventually_ge_atTop 1)] with i t b
  refine ⟨_,_,?_,t⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 8≠0)).mp
  exact (SigmaHeron.upper d (power 2 V) i).trans (Nat.pow_le_pow_right b (by decide : 2≤8))

theorem realize (s : Sample u x V H K p) (cap : Capture s.top x p) :
    ∃ (T : Set (U u)) (k m : ℕ) (I : Type) (_ : Fintype I) (Z : I → U u)
      (d : ℕ) (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (a : ℕ),
      Prediction (SigmaRoute.top (by decide : 0<2) s.top) x p T k m Z G D a := by
  obtain ⟨T,v⟩ := source s cap
  obtain ⟨T,k,I,t,Z,w⟩ := SigmaViolet.frame v
  obtain ⟨d,C,h⟩ := SigmaHeron.plan w
  obtain ⟨S,Y,g⟩ := prepare h (window s h.size)
  obtain ⟨D,f⟩ := g.program
  obtain ⟨a,b⟩ := f.interval w.free g.window
  exact ⟨T,k,_,I,t,Z,d,_,D,a,w,h.size,fun _ => rfl,f,b⟩

#print axioms source
#print axioms window
#print axioms realize

end
end SigmaSounding

/- No finite set of parameters can capture the divisors on this interval, even with propagation only from already known inputs. -/

namespace SigmaSounding
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaWidePath (Tables)
open SigmaProbes (form sample combine compose)
open SigmaForecast (Vec Duo)
open SigmaViolet (Frame)
open SigmaFalcon (Engine input)
open SigmaFinch (read Displays)
open SigmaRange (Dash)
open SigmaEagle (tail divs Prediction Program Correct)
variable {u : Ultrafilter ℕ} {V H K p x b n : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)} {z : U u}
variable {d k m a : ℕ} {I : Type} [Fintype I] {Z : I → U u}
variable {G : ℕ → Engine I d} {D : ℕ → ℕ → Duo I} 
variable {B : ℕ → I → ℕ} {h f : ℕ → ℕ} {C : ℕ → I → Vec I}


open SigmaMarsh (Sample)
open SigmaDahlia (Capture)
open SigmaEgret (labels MatchAt many)

theorem recurrence (s : Sample u x V H K p)
    (r : Prediction (SigmaRoute.top (by decide : 0<2) s.top) x p T k m Z G D a) :
    ∃ (B : ℕ → I → ℕ) (h f : ℕ → ℕ),(∀ j,Dash u (SigmaRoute.power 2 V) (fun i => B i j)) ∧
      Dash u (SigmaRoute.power 2 V) h ∧
      ∀ᶠ i in u,MatchAt (SigmaRoute.power 2 V) x p Z G D a B h f i := by
  have t : 0<2 := by decide
  obtain ⟨B,e,g,v⟩ := labels r.frame
  have c := (SigmaRoute.lists t).mp ((r.program.1.pair r.program.2.1).pair g)
  obtain ⟨h,f,w,y⟩ := s.returns c (v.and r.works)
  refine ⟨B,h,f,e,(SigmaRoute.short t).mpr w,?_⟩
  filter_upwards [y] with i q
  obtain ⟨pos,⟨tag,good⟩,z,j,b⟩ := q
  have d := congrArg Prod.fst j
  refine ⟨pos,b,congrArg Prod.fst d,congrArg Prod.snd d,congrArg Prod.snd j,tag,?_⟩
  simpa only [SigmaRoute.power,z] using good
 
theorem obstruction (s : Sample u x V H K p) : ¬Capture s.top x p := by
  intro cap
  obtain ⟨T,k,m,I,t,Z,d,G,D,a,r⟩ := realize s cap
  obtain ⟨B,h,f,b,w,y⟩ := recurrence s r
  exact SigmaCondor.contradiction s.chain (SigmaRoute.top (by decide : 0<2) s.top)
    w (y.mono fun _ i => i.pos) (many r y w b)

#print axioms recurrence
#print axioms obstruction

end
end SigmaSounding

/- An infinite sequence of independent outputs with finite nested supports, sampled at exactly the original scales. -/

namespace SigmaSounding
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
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


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)

open SigmaPeony (Data Rows)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}

theorem sequence (s : Sample u x V H K p) :
    ∃ f y,Sequence s.top x p f y := by
  let r := N u (origin x p)
  let Q := {T : Set (U u) // T.Finite ∧ r∈T}
  have bad (T : Q) : ∃ (i : Offset u V) (a : ℕ → ℕ),
      N u (current x p i.val)∈field s.top T.val ∧ N u a∈outputs u x p i.val ∧
      (∀ᶠ j in u,a j≤ V j^7) ∧ N u a∉field s.top T.val := by
    by_contra! t
    refine obstruction s ⟨T.val,T.property.1,le_acl _ (subset_adjoin _ _ T.property.2),?_⟩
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

structure Bundle (l : Tendsto V u atTop) (x p : ℕ → ℕ) (f : ℕ → Offset u V)
    (y : ℕ → ℕ → ℕ) (D : ℕ → Set (U u)) (v : Ultrafilter ℕ) (t : ℕ → SigmaTri.Sample)
    : Prop where
  seq : Sequence l x p f y
  inputs : Data l V D y
  samples : Rows u v V V D y t
  prior : ∀ i,N u (current x p (f i).val)∈cl (D i ∪ history u x p y i)

theorem bundle (s : Sample u x V H K p) :
    ∃ f y D v t,Bundle s.top x p f y D v t := by
  obtain ⟨f,y,b⟩ := sequence s
  obtain ⟨D,e,k,w,q⟩ := b.support
  have a : Data s.top V D y := ⟨bounded s,SigmaRange.base u V,e,k,w,b.free⟩
  obtain ⟨v,t,u⟩ := a.rows
  exact ⟨f,y,D,v,t,b,a,u,q⟩

#print axioms sequence
#print axioms bundle

end
end SigmaSounding

/- The number of parameters needed to reach a terminal field grows at most linearly with the number of input copies. -/

namespace SigmaSounding
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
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

theorem linear (l : Tendsto V u atTop) (p : 0<ε) (b : ε≤1) :
    ∃ k : ℕ,∀ S : Set (U u),S.Finite → (∀ a∈S,a∈small (rate_top l)) →
      ∃ m : ℕ,∀ h : Fin m → ℕ → ℕ,(∀ j,∀ᶠ i in u,0< h j i ∧ h j i≤ V i^7) →
      ∃ T : Finset (U u),T.card < m*k ∧ End l ε (adjoin ℚ (T : Set (U u))) ∧
        S⊆(cl (T : Set (U u)) : Set (U u)) ∧ ∀ j,N u (h j)∈cl (T : Set (U u)) := by
  obtain ⟨d,t⟩ := exists_nat_gt (16/ε)
  have e := (div_lt_iff₀ p).mp t
  refine ⟨d+2,?_⟩
  intro S fin bound
  obtain ⟨β,_,g⟩ := finite l fin bound
  obtain ⟨r,y⟩ := exists_nat_gt β
  let m := fin.toFinset.card+r+1
  have h₁ : fin.toFinset.card< m := by unfold m;omega
  have h₂ : 0<(m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h₁
  have h₃ : β<(m:ℝ) := y.trans_le (by exact_mod_cast (by unfold m;omega : r≤ m))
  refine ⟨m,?_⟩
  intro f a
  let R := univ.image (N u ∘ f)
  have w := copies g f a univ
  rw [card_univ,Fintype.card_fin,Nat.cast_ofNat,←coe_image] at w
  have z : 2*(β+(m:ℝ)*7)< ((m*d:ℕ):ℝ)*ε := by
    rw [Nat.cast_mul,mul_assoc]
    linarith only [h₃,mul_lt_mul_of_pos_left e h₂]
  obtain ⟨T,k,_,q⟩ := SigmaOrchid.stop w b z
  refine ⟨fin.toFinset ∪ R ∪ T,?_,?_⟩
  · apply (card_union_le _ _).trans_lt
    apply (Nat.add_le_add (card_union_le _ _) k).trans_lt
    have r₀ : R.card≤ m := card_image_le.trans (by simp)
    rw [Nat.mul_add]
    omega
  rw [coe_union,coe_union,fin.coe_toFinset]
  refine ⟨q,fun _ h => le_acl _ (subset_adjoin _ _ (.inl (.inl h))),?_⟩
  intro i
  exact le_acl _ (subset_adjoin _ _ (.inl (.inr (mem_image_of_mem _ (mem_univ i)))))

#print axioms linear

end
end SigmaSounding

/- On the common fibre, any fixed positive earning threshold leaves at least one transition outside a terminal field. -/

namespace SigmaSounding
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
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

def Covers (b : Bundle l x p f y D v t) (E : IntermediateField ℚ (U v)) :=
  ∀ (q : Choice t) (i : ℕ),pull (b.samples.projects q) (N u (current x p (f i).val))∈E →
    pull (b.samples.projects q) (N u (y i))∈E

lemma Bundle.inside (b : Bundle l x p f y D v t) (q : Choice t)
    (c : Covers b E.acl) (d : ∀ z∈D k,pull b.samples.head z∈E.acl)
    (w : pull (b.samples.projects q) (N u (origin x p))∈E.acl) :
    ∀ i< k,pull (b.samples.projects q) (N u (y i))∈E.acl := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro u₀
    apply c q i
    apply transport _ (b.prior i) (acl_acl _)
    rintro _ (z|rfl|⟨j,h,rfl⟩)
    · rw [b.samples.same b.inputs.mono q z]
      exact d _ (b.inputs.mono u₀.le z)
    · exact w
    exact ih j h (lt_trans h u₀)

lemma Bundle.labels (b : Bundle l x p f y D v t) (k : ℕ) :
    ∀ z∈pull b.samples.head '' D k,z∈small (rate_top (l.comp b.samples.head)) := by
  rintro _ ⟨a,e,rfl⟩
  exact SigmaDouble.along_map (l:=l) b.samples.head (SigmaTables.mem_constants.mp (b.inputs.shared k e)).1

theorem Bundle.scarce (s : Sample u x V H K p) (b : Bundle s.top x p f y D v t)
    (a : 0<ε) (w : ε≤1) :
    ∃ E : IntermediateField ℚ (U v),End (s.top.comp b.samples.head) ε E ∧ ¬Covers b E.acl := by
  obtain ⟨k,g⟩ := linear (s.top.comp b.samples.head) a w
  obtain ⟨m,h⟩ := g _ ((b.inputs.finite k).image (pull b.samples.head)) (b.labels k)
  obtain ⟨q,e⟩ := b.samples.free k m
  have r (q : Choice t) : ∀ᶠ i in v,0< (origin x p ∘ index t q) i ∧
      (origin x p ∘ index t q) i≤ (V ∘ first t) i^7 := by
    filter_upwards [(b.samples.projects q).eventually (start s)] with i p
    simpa only [Function.comp_apply,b.samples.scale q] using p
  obtain ⟨T,t,c,d,a⟩ := h (fun j => origin x p ∘ index _ (q j)) (fun j => r (q j))
  refine ⟨_,c,?_⟩
  intro z
  have j := dimension (F:=T) e (fun w =>
    b.inside (q w.1) z (k:=k) (fun z l => d ⟨z,l,rfl⟩)
      (by rw [show pull (b.samples.projects (q w.1)) (N u (origin x p))=_
        from pull_at (b.samples.projects (q w.1)) (origin x p)];exact a w.1)
      w.2.val w.2.isLt)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at j
  exact t.not_ge j

#print axioms Bundle.inside
#print axioms Bundle.labels
#print axioms Bundle.scarce

end
end SigmaSounding
