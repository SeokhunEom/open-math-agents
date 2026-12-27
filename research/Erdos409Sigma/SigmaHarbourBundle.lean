import SigmaHarbourSample

/-! At the larger cutoff, squaring the scale places all outputs within
the previous height bound. Their coefficient fields are unchanged. -/

namespace SigmaHarbour
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl field)
open IntermediateField
open SigmaQuint (Offset)
open SigmaIris (current outputs)
open SigmaBay (origin)
open SigmaTables (constants plain)
open SigmaPeony (part Data Rows)
open SigmaDahlia (Capture history)
open SigmaRoute (power)
variable {u v : Ultrafilter ℕ} {V H K p x : ℕ → ℕ} {l : Tendsto V u atTop}
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
variable {t : ℕ → SigmaTri.Sample}

structure Sequence (l : Tendsto V u atTop) (x p : ℕ → ℕ)
    (f : ℕ → Offset u V) (y : ℕ → ℕ → ℕ) : Prop where
  start : ∀ i,N u (current x p (f i).val)∈field l (history u x p y i)
  shows : ∀ i,N u (y i)∈outputs u x p (f i).val
  cost : ∀ i,∀ᶠ j in u,y i j≤ V j^9
  fresh : ∀ i,N u (y i)∉field l (history u x p y i)

def rescale (f : ℕ → Offset u V) : ℕ → Offset u (power 2 V) :=
  fun i => ⟨(f i).val,(SigmaRoute.short (by decide : 0<2)).mpr (f i).property⟩

lemma Sequence.rescaled (b : Sequence l x p f y) :
    SigmaDahlia.Sequence (SigmaRoute.top (by decide : 0<2) l) x p (rescale f) y := by
  have c : 0<2 := by decide
  refine ⟨fun i => (SigmaRoute.field_power c l).mpr (b.start i),b.shows,?_,
    fun i h => b.fresh i ((SigmaRoute.field_power c l).mp h)⟩
  intro i
  filter_upwards [b.cost i,l.eventually (eventually_ge_atTop 1)] with j m d
  rw [SigmaRoute.power,←pow_mul]
  exact m.trans (Nat.pow_le_pow_right d (by decide))

lemma Sequence.free (b : Sequence l x p f y) (k : ℕ) :
    AlgebraicIndependent (lookup l plain) (SigmaTables.coords u (part y k)) := by
  have c : 0<2 := by decide
  have e : (lookup (SigmaRoute.top c l) plain).toSubfield=(lookup l plain).toSubfield := by
    ext a
    change a∈lookup (SigmaRoute.top c l) plain ↔ a∈lookup l plain
    rw [mem_lookup,mem_lookup,SigmaRoute.lists c]
  have z : AlgebraicIndependent (lookup (SigmaRoute.top c l) plain).toSubfield
      (SigmaTables.coords u (part y k)) := b.rescaled.free k
  rw [e] at z
  exact z

lemma Sequence.support (b : Sequence l x p f y) :
    ∃ D : ℕ → Set (U u),(∀ i,(D i).Finite) ∧ Monotone D ∧ (∀ i,D i⊆constants l) ∧
      ∀ i,N u (current x p (f i).val)∈cl (D i ∪ history u x p y i) := by
  obtain ⟨D,k,g,h,d⟩ := b.rescaled.support
  rw [SigmaRoute.constants_power (by decide : 0<2) l] at h
  exact ⟨D,k,g,h,d⟩

theorem sequence (s : Sample u x V H K p) (h : ¬Capture s.top x p) :
    ∃ f y,Sequence s.top x p f y := by
  let r := N u (origin x p)
  let Q := {T : Set (U u) // T.Finite ∧ r∈T}
  have bad (T : Q) : ∃ (i : Offset u V) (a : ℕ → ℕ),
      N u (current x p i.val)∈field s.top T.val ∧ N u a∈outputs u x p i.val ∧
      (∀ᶠ j in u,a j≤ V j^9) ∧ N u a∉field s.top T.val := by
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

structure Bundle (l : Tendsto V u atTop) (x p : ℕ → ℕ) (f : ℕ → Offset u V)
    (y : ℕ → ℕ → ℕ) (D : ℕ → Set (U u)) (v : Ultrafilter ℕ) (t : ℕ → SigmaTri.Sample)
    : Prop where
  seq : Sequence l x p f y
  inputs : Data l V D y
  samples : Rows u v V V D y t
  prior : ∀ i,N u (current x p (f i).val)∈cl (D i ∪ history u x p y i)

theorem bundle_of (s : Sample u x V H K p) (h : ¬Capture s.top x p) :
    ∃ f y D v t,Bundle s.top x p f y D v t := by
  obtain ⟨f,y,b⟩ := sequence s h
  obtain ⟨D,e,k,w,q⟩ := b.support
  have a : Data s.top V D y := ⟨bounded s,SigmaRange.base u V,e,k,w,b.free⟩
  obtain ⟨v,t,u⟩ := a.rows
  exact ⟨f,y,D,v,t,b,a,u,q⟩

#print axioms Sequence.rescaled
#print axioms Sequence.free
#print axioms Sequence.support
#print axioms sequence
#print axioms Bundle.mk
#print axioms bundle_of

end
end SigmaHarbour
