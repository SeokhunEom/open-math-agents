import SigmaBranchEvaluation

/-! A broad sample of three transitions cannot lie on a moving cubic in the first three coordinates of the record. -/

namespace SigmaBranch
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open MvPolynomial SigmaPlace
open SigmaCofactor (shift)

def district (N : ℕ) (a q : ℕ → ℕ) :=
  Chain N 3 a q ∧ a 0^3≤N^5 ∧ q 0^3≤N^5 ∧ a 1^3≤N^5 ∧ q 1^3≤N^5 ∧ (a 1*a 2)^3≤N^10

lemma first (s : district n a q) : region n a q := by
  obtain ⟨t,f,g,b,_⟩ := s
  refine ⟨⟨fun j _ => t.1 j (by omega),fun j _ => t.2 j (by omega)⟩,f,g,?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul f b).trans (by rw [←pow_add])

lemma second (s : ∀ᶠ i in u,district (N i) (A i) (R i)) :
    ∀ᶠ i in u,region (N i) (shift A 1 i) (shift R 1 i) := by
  filter_upwards [s] with i h
  obtain ⟨t,_,_,p,q,r⟩ := h
  exact ⟨⟨fun j _ => t.1 (1+j) (by omega),fun j _ => t.2 (1+j) (by omega)⟩,p,q,r⟩

def hit (p : Form) (a q r : ℕ) :=
  p.totalDegree≤3 ∧ p≠0 ∧ eval (inputAt a q r) p=0

theorem avoid (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,district (N i) (A i) (R i)) (d : Broad u N (start R A 0))
    {p : ℕ → Form} (c : Small u N plain p) :
    ¬∀ᶠ i in u,hit (p i) (A i 0) (R i 0) (R i 1) := by
  intro t
  have h := s.mono fun _ a => first a
  obtain ⟨P,Q,f⟩ := window l h d
  obtain ⟨G,H,e⟩ := window l (second s)
    (forward (s.mono fun _ v => v.1) d 1 (by decide))
  have b := free f e (distinct h) 3
  let y := fun i j => eval (inputAt (A i 0) (R i 0) (R i 1)) (generators j)
  have g : LinearIndependent (lookup l plain) (fun j => liftQ u (fun i => y i j)) := by
    rwa [show (fun j => liftQ u (fun i => y i j))=_ from funext (eval_basis f.step)]
  have w := nonvanishing g (c.map vector) (t.mono fun _ k => nonzero k.1 k.2.1)
  obtain ⟨i,n,v⟩ := (w.and t).exists
  exact n ((eval_vector v.1 _).trans v.2.2)

#print axioms first
#print axioms second
#print axioms avoid
end
end SigmaBranch
