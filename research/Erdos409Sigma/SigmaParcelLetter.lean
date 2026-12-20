import SigmaParcelSize
import SigmaLookupAll

/-! A self-delimiting entry for a rational number, with a bound in terms of its logarithmic height. -/

namespace SigmaParcel
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}

def letter (x : ℚ) (k : ℕ) :=
  pair x.num.toNat (pair (-x.num).toNat (pair x.den k))

lemma inject {x y : ℚ} (e : letter x k=letter y j) : x=y ∧ k=j := by
  obtain ⟨p,g⟩ := decode e
  obtain ⟨m,b⟩ := decode g
  obtain ⟨d,t⟩ := decode b
  refine ⟨?_,t⟩
  have w : x.num=y.num := by omega
  calc
    x = (x.num:ℚ)/x.den := (Rat.num_div_den x).symm
    _ = (y.num:ℚ)/y.den := by rw [w,d]
    _ = y := Rat.num_div_den y

def overhead := 3*log 8+6*log 2

lemma cost (x : ℚ) (k : ℕ) :
    length (letter x k) ≤ overhead+6*height x+length k := by
  have h (v : ℕ) (e : v≤ max x.num.natAbs x.den) :
      length v≤ log 2+height x := SigmaLookup.bounded x e
  have a := h x.num.toNat (by omega)
  have b := h (-x.num).toNat (by omega)
  have c := h x.den (le_max_right ..)
  unfold letter overhead
  have g := cap x.num.toNat (pair (-x.num).toNat (pair x.den k))
  have m := cap (-x.num).toNat (pair x.den k)
  have d := cap x.den k
  linarith only [a,b,c,g,m,d]

#print axioms letter
#print axioms inject
#print axioms overhead
#print axioms cost
end
end SigmaParcel
