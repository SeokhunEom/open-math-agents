import SigmaStripUncovered

/-! Failure of both sampling conditions gives bounded fibres and curve covers on the same set of samples. -/

namespace SigmaStripCover
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaStrip (Probe complexity Pass)
open SigmaStripSample (Spread)
open SigmaGenericPair (Diffuse)
open SigmaSieve (Chain)

variable {n m d b e k w : ℕ} {E F : Finset Pair} {V W : Set Pair}
variable {X Y : Set ℕ} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}
variable {j : ℕ}
open SigmaStrip (Wide InStrip)

def Values (N q a : ℕ → ℕ) (X : Set ℕ) (n : ℕ) : Set Pair :=
  {z | ∃ i∈X,N i=n ∧ (q i,a i)=z}

lemma bounded (h : ¬Rich u N q a) :
    ∃ X∈u,∃ d,∀ n,Fibres d (Values N q a X n) := by
  unfold Rich at h
  push Not at h
  obtain ⟨X,k,d,b⟩ := h
  refine ⟨X,k,d,?_⟩
  intro n p S f
  by_contra! e
  have g (m : ℕ) (hm : m∈S) : ∃ i,i∈X ∧ N i=n ∧ (q i,a i)=(p,m) := f m hm
  choose! r y z w using g
  have v (m) (hm : m∈S) : a (r m)=m := congrArg Prod.snd (w m hm)
  have inj : Set.InjOn r (S : Set ℕ) := by
    intro x hx t ht h
    rw [←v x hx,h,v t ht]
  apply b n p (S.image r) (by rwa [card_image_iff.mpr inj])
  · intro i hi
    obtain ⟨m,l,rfl⟩ := mem_image.mp hi
    exact ⟨y m l,z m l⟩
  · intro i hi
    obtain ⟨m,l,rfl⟩ := mem_image.mp hi
    exact congrArg Prod.fst (w m l)
  intro i hi j hj c
  obtain ⟨x,l,rfl⟩ := mem_image.mp hi
  obtain ⟨t,f,rfl⟩ := mem_image.mp hj
  rw [v x l,v t f] at c
  rw [c]

lemma local_bound (h : ¬Wide u N q a) :
    ∃ X∈u,∃ d,∀ n,0 < n → Local n d (Values N q a X n) := by
  unfold Wide at h
  push Not at h
  obtain ⟨X,k,e,d,b⟩ := h
  refine ⟨X,k,e+d+2,?_⟩
  intro n p m w l
  obtain ⟨s,c,z,g,r⟩ := b n m w (power p (by omega : e≤ e+d+2) l)
  refine ⟨s,by omega,z,by omega,?_⟩
  rintro q' a' ⟨i,hi,eq,f⟩ a b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
  exact or_iff_not_imp_left.mpr (r i ⟨hi,eq,a,b⟩)

theorem confined (h : ¬Spread u N q a) :
    ∃ X∈u,∃ d,∀ n,0 < n → Narrow n d (Values N q a X n) := by
  obtain ⟨X,hx,s,t⟩ := bounded (fun k => h (Or.inl k))
  obtain ⟨Y,hy,d,e⟩ := local_bound (fun k => h (Or.inr k))
  refine ⟨X ∩ Y,inter_mem hx hy,s+d,fun n p => ?_⟩
  constructor
  · intro y S f
    apply le_trans _ (Nat.le_add_right ..)
    apply t n y S
    intro a' k
    obtain ⟨i,hi,r⟩ := f a' k
    exact ⟨i,hi.1,r⟩
  intro m w l
  obtain ⟨v,c,z,b,r⟩ := e n p m w (power p (Nat.le_add_left ..) l)
  refine ⟨v,by omega,z,by omega,?_⟩
  rintro q' a' ⟨i,hi,k⟩
  exact r q' a' ⟨i,hi.2,k⟩

#print axioms bounded
#print axioms local_bound
#print axioms confined
end
end SigmaStripCover
