import SigmaSharpBands

/-! The relative Jacobian inequality for one transition without restrictions on either cofactor. -/

namespace SigmaSharp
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
open SigmaDouble
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)

theorem basic
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (d : Broad u N (input a q)) (g : AlgebraicIndependent (lookup l plain) (pair u a q))
    (ax : SigmaTables.axes P Q (pair u a q))
    (tx : IsAlgebraic (Surface l (pair u a q)) X)
    (ty : IsAlgebraic (Surface l (pair u a q)) Y)
    (hx : ∀ᶠ i in u,den (X.rep i) ≤ rate N i)
    (hy : ∀ᶠ i in u,den (Y.rep i) ≤ rate N i)
    (eq : W=SigmaTables.jac P Q (variableAt u r) X Y) (nw : W≠0) :
    Tiny u (rate N) (fun i =>
      price (a i) (q i) (r i) (X.rep i) (Y.rep i) (W.rep i)+rate N i) := by
  intro ε j
  by_contra w
  have ht := Ultrafilter.eventually_not.mpr w
  have uε : 0< ε/3 := by positivity
  obtain ⟨k,K,c,o⟩ := SigmaSharp.offers (x:=X.rep) (y:=Y.rep) (z:=W.rep) l uε h
    hx hy (by
      filter_upwards [ht] with i hi
      rw [show 3*(ε/3)=ε by ring]
      exact lt_of_not_ge hi)
  have b' : ∀ᶠ i in u,∀ j,input a q i j<N i^6 := by
    filter_upwards [h,l.eventually (eventually_gt_atTop 1)] with i t pos
    intro k'
    cases k'
    · exact t.src.base.trans_lt (Nat.pow_lt_pow_right pos (by decide))
    exact t.src.other.trans_lt (Nat.pow_lt_pow_right pos (by decide))
  obtain ⟨S,f,i,x,y⟩ := finite_parameters tx ty
  rw [←coords_pair] at g
  obtain ⟨v,t,z,a₁,a₂⟩ := selectRows g d (small_labels l f i) b' c
  have e : Samples u v N a q S k K t := ⟨z,a₁,a₂⟩
  exact exclude e h ax f i x y eq nw uε o

lemma negligible {X : U u} (h : X ∈ regular l) :
    Tiny u (rate N) (fun i => den (X.rep i)) := by
  simp_rw [den_eq]
  exact h

theorem sharp
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (d : Broad u N (input a q)) (g : AlgebraicIndependent (lookup l plain) (pair u a q))
    (ax : SigmaTables.axes P Q (pair u a q))
    (tx : IsAlgebraic (Surface l (pair u a q)) X)
    (ty : IsAlgebraic (Surface l (pair u a q)) Y)
    (hx : X∈regular l) (hy : Y∈regular l)
    (eq : W=SigmaTables.jac P Q (variableAt u r) X Y) (nw : W≠0) :
    Tiny u (rate N) (fun i =>
      price (a i) (q i) (r i) (X.rep i) (Y.rep i) (W.rep i)+rate N i) := by
  exact basic h d g ax tx ty
    (by simpa only [one_mul] using negligible hx 1 (by norm_num))
    (by simpa only [one_mul] using negligible hy 1 (by norm_num)) eq nw

#print axioms basic
#print axioms sharp
end
end SigmaSharp
