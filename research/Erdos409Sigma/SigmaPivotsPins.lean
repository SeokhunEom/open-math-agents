import SigmaPivotsPair

/-! Represent a line of four square bases by two integer points having different first coordinates. -/

namespace SigmaPivots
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
open SigmaUltralog (N Z N_add N_mul)
variable {A I : Type} {u : Ultrafilter ℕ} {s : ℕ → A → ℕ}
variable {q a : ℕ → I → ℕ → ℕ}
variable {L : IntermediateField ℚ (U u)}

abbrev Label := Bool × Fin 4
abbrev Marks := Label → ℕ

def Pins (p : Marks) (q : ℕ → ℕ) :=
  ∀ j : Fin 4, q j*p (true,0)+p (true,j)*p (false,0)+p (false,j)*q 0 =
    q j*p (false,0)+p (true,j)*q 0+p (false,j)*p (true,0)

structure Short (N : ℕ) (p : Marks) : Prop where
  first : p (true,0) ≠ p (false,0)
  bounds : ∀ i,0 < p i ∧ p i ≤ N^6

lemma pin_mem {x y c d m n : U u} (e : x*m+c*n+d*y=x*n+c*y+d*m)
    (v : m ≠ n) (a : m ∈ L) (b : n ∈ L) (g : c ∈ L) (h : d ∈ L)
    (k : y ∈ L) : x ∈ L := by
  have p : x=(c*y+d*m-(c*n+d*y))/(m-n) := by
    apply (eq_div_iff (sub_ne_zero.mpr v)).mpr
    linear_combination e
  rw [p]
  exact div_mem (sub_mem (add_mem (mul_mem g k) (mul_mem h a))
    (add_mem (mul_mem g b) (mul_mem h k))) (sub_mem a b)

lemma pins_mem (p : ℕ → Marks) (sp : ∀ n,p n (true,0) ≠ p n (false,0))
    (d : ∀ j, Z u p j ∈ Hull (Z u s)) (e : ∀ n i,Pins (p n) (q n i))
    (i : I) (j : ℕ) (l : j ≤ 3) : Z u (col q j) i ∈ shared u s q := by
  have v : Z u p (true,0) ≠ Z u p (false,0) := by
    intro a
    obtain ⟨n,h⟩ := (mk_eq_mk.mp a).exists
    exact sp n (by exact_mod_cast h)
  let k : Fin 4 := ⟨j,by omega⟩
  have g (r) := shared_sub u s q (d r)
  refine pin_mem ?_ v (g (true,0)) (g (false,0)) (g (true,k)) (g (false,k)) (initial_in u s q i)
  simp only [Z,col,←N_mul,←N_add]
  exact congrArg (N u) (funext (fun n => e n i k))

#print axioms pin_mem
#print axioms pins_mem
end
end SigmaPivots
