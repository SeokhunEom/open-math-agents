import SigmaDuneHeight

/-! The affine selection forbids positive average logarithmic gain in the second direction. -/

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

theorem exclude [Finite J] (e : Samples u v N a q T k K t)
    (p : ∀ᶠ i in u,0< a i) (h : ∀ᶠ i in u,∀ j,input a q i j< N i^6)
    (ax : SigmaTables.axes P Q (pair u a q)) (wf : T.Finite) (inc : T ⊆ constants l)
    (m : ∀ j,X j∈closureOf (carrier T a q))
    (nx : ∀ j,X j≠0) (ny : ∀ j,Y j≠0) (eq : ∀ j,Q (X j)=Y j*X j/variableAt u q)
    (d : 0<δ) (r : Gain N a q X Y δ k K) : False := by
  obtain ⟨A,hA,s,acc⟩ := e.accounts l wf inc
  obtain ⟨B,bnd⟩ := SigmaDouble.expenses (l:=e.top l) acc.small acc.pos
  obtain ⟨n,g⟩ := exists_nat_gt ((B+1)/δ)
  have j : B+1 ≤ (Fintype.card (Fin n):ℝ)*δ := by
    rw [Fintype.card_fin]
    exact ((div_lt_iff₀ d).mp g).le
  obtain ⟨f,ai⟩ := acc.independent n
  obtain ⟨D,c⟩ := coordinates ai
  have ma (i) : Match (Z v s) (Z v (column f a) i) (Z v (column f q) i)
      (maps e f i) (carrier T a q) (rationalDer P) (rationalDer Q) :=
    matches_pair _ inc ax (acc.named (f i))
  have ln := line acc f
  have frm := make_frame c ln ma m nx (Y:=Y) (R:=variableAt u q) eq
    (fun i => (pull_at (e.projects (f i)) q).symm)
  refine frm.limit (rate_top (e.top l)) (small_source acc h f) ln.member
    (fun i j => (ma i).mem (m j)) ln.ne ?_ ?_ j acc.pos bnd (scores e p r f)
  · intro i
    exact mk_ne_zero.mpr ((positive e p f i).mono fun _ w => Nat.cast_ne_zero.mpr w.ne')
  exact fun i k => (map_ne_zero_iff (maps e f i) (maps e f i).injective).mpr (ny k)

#print axioms exclude
end
end SigmaDune
