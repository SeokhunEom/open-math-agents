import SigmaCofactorLists

/-! If no power saving holds, we may sample above every fixed exponent while escaping every rare list. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}
open SigmaTables (Broad atIndex input)
open SigmaSieve (Chain)
open SigmaOrbit (boundedHeight)
variable {A Q : ℕ → ℕ → ℕ} {j : ℕ}

variable {d : ℕ → ℕ} {f : ℕ → I} {X : Set ℕ}

theorem choose_broad
    (s : ∀ (D : ℕ) (V : ℕ → Finset I),RareList V → ∃ i∈X,D≤d i ∧ f i∉V (N i)) :
    ∃ u : Ultrafilter ℕ,X∈u ∧ Tendsto d u atTop ∧ Broad u N f := by
  have : (avoidFilter N d f X).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨D,V,h,t⟩
    obtain ⟨i,p,k,w⟩ := s D V h
    exact t i p k w
  let u := Ultrafilter.of (avoidFilter N d f X)
  have get (Y : Set ℕ) (e : Y ∈ avoidFilter N d f X) : Y∈u :=
    Ultrafilter.mem_coe.mp (Ultrafilter.of_le _ e)
  refine ⟨u,get X ⟨0,_,rare_empty,fun _ p _ _ => p⟩,tendsto_atTop.mpr ?_,?_⟩
  · intro k
    exact get {i | k≤d i} ⟨k,_,rare_empty,fun _ _ h _ => h⟩
  intro k V p
  exact get {i | f i∉V (N i)} ⟨0,V,⟨k,p⟩,fun _ _ _ h => h⟩

def SmallLists (R : ℕ → ℕ → I → Prop) :=
  ∃ d : ℕ, 0<d ∧ ∀ᶠ n in atTop,
    ∃ E : Finset I, E.card^(d+1) ≤ n^d ∧ ∀ x,R n d x → x∈E

theorem compact [Countable I] [Nonempty I] (R : ℕ → ℕ → I → Prop)
    (h : ¬ SmallLists R) :
    ∃ (u : Ultrafilter ℕ) (N d : ℕ → ℕ) (f : ℕ → I),
      Tendsto N u atTop ∧ Tendsto d u atTop ∧ Broad u N f ∧ ∀ᶠ i in u,R (N i) (d i) (f i) := by
  obtain ⟨t,ht⟩ := exists_surjective_nat (ℕ × ℕ × I)
  let N := fun i => (t i).1
  let d := fun i => (t i).2.1
  let f := fun i => (t i).2.2
  let X := {i | d i≤N i ∧ R (N i) (d i) (f i)}
  have s : ∀ (D : ℕ) (V : ℕ → Finset I),RareList V → ∃ i∈X,D≤d i ∧ f i∉V (N i) := by
    rintro D V ⟨k,p⟩
    by_contra! e
    let m := D+k+1
    refine h ⟨m,by dsimp [m];omega,?_⟩
    filter_upwards [p,eventually_ge_atTop m,eventually_gt_atTop 0] with n z b a
    refine ⟨V n,SigmaPrefixList.relax (m:=k+1) (k:=m+1) a (by dsimp [m];omega)
      z (by omega),?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := ht (n,m,x)
    have u : N i=n := congrArg Prod.fst hi
    have v : d i=m := congrArg (fun y => y.2.1) hi
    have w : f i=x := congrArg (fun y => y.2.2) hi
    have l : i∈X := by
      change d i ≤ N i ∧ R (N i) (d i) (f i)
      rw [u,v,w]
      exact ⟨b,hx⟩
    have j := e i l (by rw [v];dsimp [m];omega)
    rwa [u,w] at j
  obtain ⟨u,p,a,b⟩ := choose_broad s
  have r : ∀ᶠ i in u,d i≤N i ∧ R (N i) (d i) (f i) := p
  exact ⟨u,N,d,f,tendsto_atTop.mpr (fun k => ((a.eventually (eventually_ge_atTop k)).and r).mono
    (fun _ h => h.1.trans h.2.1)),a,b,r.mono fun _ x => x.2⟩

#print axioms choose_broad
#print axioms compact
end
end SigmaCofactor
