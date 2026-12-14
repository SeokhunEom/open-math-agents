import SigmaIntersectionAll

/-! A polynomial with a rational ultraproduct root after passing to a finer sample already had a root. -/

namespace SigmaPullback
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
open SigmaIntersection SigmaCopies
open Polynomial

variable {u v : Ultrafilter ℕ} {f N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I : Type} {x : I → U u} {a : U u} {b : U v} {m : ℕ}

lemma back (h : Tendsto f v u) {p : ℕ → Prop} (e : ∀ᶠ i in v,p (f i)) :
    ∀ᶠ i in u,p i := by
  by_contra z
  obtain ⟨i,hi,hn⟩ := (e.and (h.eventually (Ultrafilter.eventually_not.mpr z))).exists
  exact hn hi

lemma root (h : Tendsto f v u) {P : (U u)[X]}
    (p : eval b (P.map (pull h))=0) : ∃ a,eval a P=0 := by
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective (liftQ u)
    (fun x => ⟨x.rep,mk_rep _⟩) P
  have e : (pull h).comp (liftQ u)=(liftQ v).comp (sampleMap f) :=
    RingHom.ext fun x => pull_mk h x
  rw [Polynomial.map_map,e,←Polynomial.map_map] at p
  have m : liftQ v ((Q.map (sampleMap f)).eval b.rep)=0 := by
    rw [←eval_map_apply,show liftQ v b.rep=b from mk_rep _]
    exact p
  let a := fun i : ℕ => Pi.evalRingHom (fun _ => ℚ) i
  have n : ∀ᶠ i in u,∃ t : ℚ,eval t (Q.map (a i))=0 := by
    apply back h
    filter_upwards [mk_eq_zero.mp m] with i hi
    have z : a (f i)=(a i).comp (sampleMap f) := rfl
    refine ⟨a i b.rep,?_⟩
    rw [z,←Polynomial.map_map,eval_map_apply]
    exact hi
  have w (i : ℕ) : ∃ t : ℚ,(∃ x,eval x (Q.map (a i))=0) → eval t (Q.map (a i))=0 := by
    by_cases s : ∃ x,eval x (Q.map (a i))=0
    · obtain ⟨x,d⟩ := s
      exact ⟨x,fun _ => d⟩
    exact ⟨0,fun t => (s t).elim⟩
  choose t d using w
  refine ⟨liftQ u t,?_⟩
  rw [eval_map_apply]
  apply mk_eq_zero.mpr
  filter_upwards [n] with i hi
  change a i (eval t Q)=0
  rw [←eval_map_apply]
  exact d i hi

#print axioms back
#print axioms root
end
end SigmaPullback

/-! The image of the projection contains all elements algebraic over it. -/

namespace SigmaPullback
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
open SigmaIntersection SigmaCopies
open Polynomial

variable {u v : Ultrafilter ℕ} {f N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I : Type} {x : I → U u} {a : U u} {b : U v} {m : ℕ}

theorem field (h : Tendsto f v u) (m : b∈Hull (pull h ∘ x)) :
    ∃ a∈Hull x,pull h a=b := by
  let : Algebra (U u) (U v) := (pull h).toAlgebra
  let : IsScalarTower ℚ (U u) (U v) := IsScalarTower.of_algebraMap_eq fun t => by simp
  have e : IsAlgebraic (U u) b := by
    apply isAlgebraic_iff_deriv_zero.mpr
    intro d
    change d.restrictScalars ℚ b=0
    apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp m)
    rintro _ ⟨i,rfl⟩
    exact d.map_algebraMap (x i)
  have p : eval b ((minpoly (U u) b).map (pull h))=0 := by
    have k := minpoly.aeval (U u) b
    rw [Polynomial.aeval_def,←Polynomial.eval_map] at k
    exact k
  obtain ⟨a,ha⟩ := root h p
  have v := (irreducible_X_sub_C a).dvd_symm (minpoly.irreducible e.isIntegral)
    (dvd_iff_isRoot.mpr ha)
  have s := map_dvd (aeval (R:=U u) b) v
  rw [minpoly.aeval,zero_dvd_iff,map_sub,aeval_X,aeval_C,sub_eq_zero] at s
  have t : pull h a=b := s.symm
  exact ⟨a,(reflects (pull h)).mp (t.symm ▸ m),t⟩

#print axioms field
end
end SigmaPullback

/-! When the scale agrees almost everywhere, the pull map preserves and reflects every grade. -/

namespace SigmaPullback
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
open SigmaIntersection SigmaCopies
open Polynomial

variable {u v : Ultrafilter ℕ} {f N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I : Type} {x : I → U u} {a : U u} {b : U v} {m : ℕ}

variable {M : ℕ → ℕ} {l' : Tendsto M v atTop}

lemma transfer (h : Tendsto f v u) (e : ∀ᶠ i in v,M i=N (f i)) (a : U u)
    (g : ℚ → ℝ → ℝ) :
    Tiny v (rate M) (fun i => g ((pull h a).rep i) (rate M i)) ↔
      Tiny u (rate N) (fun i => g (a.rep i) (rate N i)) := by
  have s : ∀ᶠ i in v,a.rep (f i)=(pull h a).rep i := by
    apply mk_eq_iff.mp (show liftQ v (a.rep ∘ f)=pull h a from ?_)
    rw [←pull_mk,liftQ,mk_rep]
  have r := e.mono fun i hi => show rate M i=rate N (f i) by rw [rate,rate,hi]
  constructor
  · intro p ε ep
    apply back h
    filter_upwards [p ε ep,s,r] with i y b w
    rwa [←b,w] at y
  intro p ε ep
  filter_upwards [h.eventually (p ε ep),s,r] with i y b w
  rw [←b,w]
  exact y

theorem grade (l : Tendsto N u atTop) (l' : Tendsto M v atTop)
    (h : Tendsto f v u) (e : ∀ᶠ i in v,M i=N (f i)) (a : U u) (m : ℕ) :
    Grade l' (pull h a) m ↔ Grade l a m := by
  rw [Grade,Grade,mem_regular,mem_regular]
  exact and_congr (transfer h e a (fun z _ => SigmaDenominators.cost z))
    (transfer h e a (fun z t => height z-m*t))

#print axioms transfer
#print axioms grade
end
end SigmaPullback

/-! Prescribe derivatives on the original independent family and use uniqueness throughout its algebraic closure. -/

namespace SigmaPullback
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
open SigmaIntersection SigmaCopies
open Polynomial

variable {u v : Ultrafilter ℕ} {f N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I : Type} {x : I → U u} {a : U u} {b : U v} {m : ℕ}

theorem descend {M : ℕ → ℕ} (l : Tendsto N u atTop) (l' : Tendsto M v atTop)
    (h : Tendsto f v u) (e : ∀ᶠ i in v,M i=N (f i))
    (ai : AlgebraicIndependent ℚ x) {D : Derivation ℚ (U v) (U v)}
    (s : Safe l' (Hull (pull h ∘ x)) D) :
    ∃ d : Derivation ℚ (U u) (U u),Safe l (Hull x) d ∧ ∀ y∈Hull x,pull h (d y)=D (pull h y) := by
  choose w hw b using fun i => field h (x:=x)
    (s.stable (pull h (x i)) (axis (pull h ∘ x) i))
  obtain ⟨d,p⟩ := algebraicIndependent_iff_deriv.mp ai w
  obtain ⟨δ,g⟩ := SigmaSharedFrame.extend (pull h) d
  have j (y) (m : y∈Hull x) : pull h (d y)=D (pull h y) := by
    rw [←g]
    apply deriv_eq_of_isAlgebraic_adjoin (mem_acl.mp ((reflects (pull h)).mpr m))
    rintro _ ⟨i,rfl⟩
    rw [Function.comp_apply,g,p,b]
  refine ⟨d,⟨?_,?_⟩,j⟩
  · intro y hy
    apply stable _ hy
    intro i
    rw [p]
    exact hw i
  intro y hy k hk
  rw [←grade l l' h e,j y hy]
  exact s.grade _ ((reflects (pull h)).mpr hy) k ((grade l l' h e y k).mpr hk)

#print axioms descend
end
end SigmaPullback
