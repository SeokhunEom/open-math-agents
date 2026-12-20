import SigmaDuneRowRep

/-! Each offer on the original indices yields a score in the selected ultrafield. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)

open SigmaVolumeModel SigmaRelativeBudget SigmaVolumeTest
open SigmaDouble (lift Samples Sample index Choice column level shifted modulus offset slope
  Accounts source rationalDer carrier closureOf matches_pair Match)
open SigmaTables (Partial Surface constants input coords plain Broad)
open SigmaLookup (lookup)
open SigmaGenericPair (variableAt pair)
open SigmaCopies (pull pull_at)
open SigmaUltralog (Z)
variable {u v : Ultrafilter ℕ} {N a q w M : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {k K : ℕ} {t : ℕ → Sample}
variable {J I A : Type} {X Y : J → U u} {s : ℕ → A → ℕ} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {δ ε : ℝ}

lemma transport [Finite J] {x y : ℕ → J → ℚ} {H : ℕ → ℝ}
    (p : ∀ᶠ n in u,0< w n)
    (m : ∀ᶠ n in u,Offers (M n) (a n) (q n) (x n) (y n) (H n)) :
    ∀ᶠ n in u,Scores (row (variableAt u a) (variableAt u q) (variableAt u w) (lift u x))
      (jac (variableAt u M) (variableAt u a) (variableAt u q) (variableAt u w) (lift u y)) n (H n) := by
  filter_upwards [p,m,row_rep (u:=u) a q w x,jac_rep (u:=u) M a q w y] with n v t r s
  obtain ⟨P,C,h,g,e⟩ := t
  refine ⟨P,C,h,g,fun b => ?_⟩
  obtain ⟨j,d⟩ := e _ v b
  refine ⟨j,?_⟩
  simp only [←r,←s]
  exact d

def Gain (N a q : ℕ → ℕ) (X Y : J → U u) (δ : ℝ) (k K : ℕ) :=
  ∀ᶠ i in u,∀ M,Band (N i) k K M →
    Offers M (a i) (q i) (fun j => (X j).rep i) (fun j => (Y j).rep i) (δ*rate N i)

#print axioms transport
#print axioms Gain
end
end SigmaDune
