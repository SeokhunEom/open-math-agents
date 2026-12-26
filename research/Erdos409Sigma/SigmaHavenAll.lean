import SigmaCoveAll
import SigmaBarAll

/-! Independence at each subpower translate of a sampled orbit. A single
positive integer of height exponent at most one cannot account for this
input, since it would also recover all later divisors on the window. -/

namespace SigmaHaven
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaRange (Dash)
open SigmaMarsh (Sample)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate Base)
open SigmaDune (base)
open SigmaDenominators (regular)
open SigmaBracketBound (baseField)
open SigmaPoplar (axis axis_le axis_lower axis_mem)
open SigmaIris (current after)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {V H K p m x q : ℕ → ℕ} {l : Tendsto V u atTop}

theorem independent (s : Sample u x V H K p) (r : Dash u V m)
    (a : ∀ᶠ i in u,0< q i) (b : boundedHeight s.top (rate V) (N u q)) :
    N u (fun i => x (p i+m i))∉base s.top q := by
  intro e
  have h := SigmaGale.seed a b (SigmaCove.broad s r) e
  apply SigmaCove.obstruction s r
  refine ⟨{N u q},Set.finite_singleton _,e,?_⟩
  intro j g z w
  have v : ∀ᶠ i in u,SigmaFrith.Possible (V i) (current x (p+m) j.val i)
      (after x (p+m) j.val i) := by
    filter_upwards [SigmaCove.possible s (r.add j.property s.top)] with i d
    simpa only [current,after,Pi.add_apply,add_assoc] using d
  obtain ⟨f,k⟩ := SigmaBar.forward h v g
  rcases w with rfl|⟨t,rfl,u₀⟩
  · exact k
  exact f t u₀

lemma outside (l : Tendsto V u atTop) (h : ∀ᶠ i in u,V i≤ q i) :
    N u q∉(baseField l).acl := by
  intro y
  obtain ⟨z,f⟩ := SigmaLookup.base_closed (l:=l) (mem_acl.mp y)
  have g : N u q∈Base l := by rw [←f];exact z.property
  apply (SigmaDenominators.large l h).2
  exact (regular l).algebraMap_mem ⟨_,inv_mem g⟩

lemma beyond (s : Sample u x V H K p) (r : Dash u V m)
    (h : ∀ᶠ i in u,V i≤ q i) (b : boundedHeight s.top (rate V) (N u q)) :
    N u (fun i => x (p i+m i))∉(axis s.top q).acl := by
  have a := (h.and (s.top.eventually (eventually_gt_atTop 0))).mono fun _ t => t.2.trans_le t.1
  exact fun e => independent s r a b (axis_le s.top q e)

theorem unlisted (s : Sample u x V H K p) (r : Dash u V m)
    (h : ∀ᶠ i in u,V i≤ q i) (b : boundedHeight s.top (rate V) (N u q)) :
    N u q∉(axis s.top (fun i => x (p i+m i))).acl := by
  intro e
  apply beyond s r h b
  change N u (fun i => x (p i+m i))∈SigmaQuota.line (baseField s.top) (N u q)
  rw [SigmaQuota.exchange (x:=N u (fun i => x (p i+m i))) e (outside s.top h)]
  exact SigmaQuota.enters _ _

/-- Putting the short integer first avoids an upper size assumption on the orbit value. -/
theorem pair (s : Sample u x V H K p) (r : Dash u V m)
    (h : ∀ᶠ i in u,V i≤ q i) (b : boundedHeight s.top (rate V) (N u q))
    (z : Bool → U u) (g : z true=N u (fun i => x (p i+m i))) (e : z false=N u q) :
    AlgebraicIndependent (baseField s.top) z := by
  let F := baseField s.top
  let E := axis s.top q
  let _ : Algebra F E := (inclusion (axis_lower s.top q)).toRingHom.toAlgebra
  have : IsScalarTower F E (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have x₀ : AlgebraicIndependent F (fun _ : Unit => z false) :=
    algebraicIndependent_unique_type_iff.mpr (e.symm ▸ fun a => outside s.top h (mem_acl.mpr a))
  have y₀ : AlgebraicIndependent E (fun _ : Unit => z true) :=
    algebraicIndependent_unique_type_iff.mpr (g.symm ▸ fun a => beyond s r h b (mem_acl.mpr a))
  obtain ⟨P,d⟩ := derivation_of_independent x₀ (fun _ => (1 : U u))
  obtain ⟨D,k⟩ := derivation_of_independent y₀ (fun _ => (1 : U u))
  let Q := D.restrictScalars F
  have c : Q (z false)=0 := by
    rw [e]
    exact D.map_algebraMap ⟨_,axis_mem s.top q⟩
  have j : Q (z true)=1 := k ()
  have f : P (z false)=1 := d ()
  apply algebraicIndependent_iff_deriv.mpr
  intro v
  refine ⟨v false • P+(v true-v false*P (z true)) • Q,?_⟩
  intro i
  cases i <;> simp only [Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,c,j,f] <;> ring

#print axioms independent
#print axioms outside
#print axioms beyond
#print axioms unlisted
#print axioms pair

end
end SigmaHaven
