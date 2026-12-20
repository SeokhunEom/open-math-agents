import SigmaQuarticMarkBranches

/-! No broad family of quartic inputs of height one supports the marked transitions. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Filter
open scoped Classical
open SigmaTables (Broad input constants)
open SigmaGenericPair (pair variableAt)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate)
variable {u : Ultrafilter ℕ} {N X T : ℕ → ℕ}
open SigmaDenominators
open SigmaUltralog (log_nat)
open SigmaBridge (Fit Path)
variable {A Q : ℕ → ℕ} {n x t q a y b : ℕ} {l : Tendsto N u atTop}

theorem exclude (s : ∀ᶠ i in u,Step (N i) (X i) (T i) (A i) (Q i))
    (b : Broad u N (input X T))
    (mx : boundedHeight l (rate N) (variableAt u X))
    (mt : boundedHeight l (rate N) (variableAt u T)) : False := by
  have x := fifth (s.mono fun _ v => v.top) mx
  have t := fifth (s.mono fun _ v => v.base) mt
  have g := independent l b (by
    filter_upwards [s,l.eventually SigmaSlab.grids,x,t] with i v o j k
    exact v.case o j k)
  have n := l.eventually (eventually_ge_atTop 256)
  by_cases h : ∀ᶠ i in u,Q i^2∣A i
  · choose! V w using fun i (e : Step (N i) (X i) (T i) (A i) (Q i))
        (p : 0< N i) (j : X i^5≤ N i^6) (k : T i^5≤ N i^6) (a : Q i^2∣A i) =>
      e.same p j k a
    apply SigmaFourth.split (v:=Q) (w:=Q) (b:=V) _ _ b mx mt g
    · filter_upwards [s,n,x,t,h] with i e z j k a
      exact w i e (by omega) j k a
    filter_upwards [s] with i e
    exact ⟨e.high,e.high⟩
  choose! Y B w using fun i (e : Step (N i) (X i) (T i) (A i) (Q i))
      (p : 256≤ N i) (j : X i^5≤ N i^6) (k : T i^5≤ N i^6) (a : ¬Q i^2∣A i) =>
    e.different p j k a
  let f : ℕ → Path := fun i => ⟨X i,T i,Q i,A i,Y i,B i⟩
  have z : ∀ᶠ i in u,Fit (N i) (f i) := by
    filter_upwards [s,n,x,t,Ultrafilter.eventually_not.mpr h] with i e v j k a
    exact w i e v j k a
  exact SigmaBridge.constrain z b mx mt g

#print axioms exclude
end
end SigmaQuarticMark
