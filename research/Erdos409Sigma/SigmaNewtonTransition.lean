import SigmaNewtonGrid

/-! If both outputs and the other input have simultaneous congruence lifts on a sufficiently large grid, the two outputs are dependent. -/

namespace SigmaNewton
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
open SigmaNewton SigmaLocal Polynomial
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N p C : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y r b : ℕ → ℕ → ℕ} {k : ℕ} {o : Bool}

def shape (o : Bool) (x : ℕ) := if o then x^2+x+1 else x+1

structure Row (o : Bool) (C N x y r b : ℕ) : Prop where
  hx : N<x ∧ x≤C*N
  hy : N<y ∧ y≤C*N
  hr : N<r ∧ r≤C*N
  hb : N<b ∧ b≤C*N
  eq : b*r^2+1=shape o x * shape (!o) y

lemma cast_eq {o : Bool} {x y r b C N : ℕ} (s : Row o C N x y r b) :
    (b:ℤ)*r^2+1=SigmaLocal.factor o (x:ℤ)*SigmaLocal.factor (!o) (y:ℤ) := by
  have t := s.eq
  cases o <;> simp [shape,SigmaLocal.factor] at t ⊢ <;> exact_mod_cast t

lemma identity (l : Tendsto N u atTop) (a : ∀ᶠ i in u,0<p i) (g : Grid u N p x)
    (e : ∀ j,∀ᶠ i in u,Row o (C (N i)) (N i) (x j i) (y j i) (r j i) (b j i))
    {P Q H : (regular l)[X]}
    (hy : ∀ j,num l (y j)=H.eval (num l (x j)))
    (hr : ∀ j,num l (r j)=P.eval (num l (x j)))
    (hb : ∀ j,num l (b j)=Q.eval (num l (x j))) :
    Q*P^2+1=SigmaLocal.factor o X * SigmaLocal.factor (!o) H := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (g.inj l a)).mono
  rintro _ ⟨j,rfl⟩
  change (Q*P^2+1).eval (num l (x j))=_
  have t := same l ((e j).mono fun i h => cast_eq h)
  cases o <;>
    simp only [Function.comp_apply,SigmaLocal.factor,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true,eval_add,eval_mul,eval_X,eval_pow,eval_one,
      ←hb,←hr,←hy] <;>
    simp only [num] <;>
    simp only [SigmaLocal.factor,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at t <;>
    simp only [←map_one (integer l),←map_add,←map_mul,←map_pow] <;>
    exact t

theorem exclude (l : Tendsto N u atTop) (c : SigmaEnvelope.Cap C)
    (a : ∀ᶠ i in u,0<p i) (h : ∀ᶠ i in u,N i≤ p i^k) (g : Grid u N p x)
    (e : ∀ j,∀ᶠ i in u,Row o (C (N i)) (N i) (x j i) (y j i) (r j i) (b j i))
    (ty : Track u p x y (2*k)) (tr : Track u p x r (2*k)) (tb : Track u p x b (2*k))
    (d : AlgebraicIndependent (Base l) (pair u (r 0) (b 0))) : False := by
  have X₀ := mobile l c (q:=x 0) ((e 0).mono fun _ s => s.hx)
  have Y₀ j := mobile l c (q:=y j) ((e j).mono fun _ s => s.hy)
  have R₀ j := mobile l c (q:=r j) ((e j).mono fun _ s => s.hr)
  have B₀ j := mobile l c (q:=b j) ((e j).mono fun _ s => s.hb)
  obtain ⟨P,m⟩ := g.graph l h R₀ tr
  obtain ⟨Q,n⟩ := g.graph l h B₀ tb
  obtain ⟨H,y'⟩ := g.graph l h Y₀ ty
  exact SigmaLocal.block ((e 0).mono fun _ s => s.hx.1.le) (num_val l (x 0)) X₀ (R₀ 0) (B₀ 0) d
    (by rw [←m,num_val]) (by rw [←n,num_val]) (identity l a g e y' m n)

#print axioms cast_eq
#print axioms identity
#print axioms exclude
end
end SigmaNewton
