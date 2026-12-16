import SigmaSharpLimit

/-! The gain cannot be uniform across a band eligible for affine selection. -/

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

def pays (u : Ultrafilter ℕ) (N a q r : ℕ → ℕ) (x y z : ℕ → ℚ) (ε : ℝ) (k K : ℕ) :=
  ∀ᶠ i in u,∀ M,Band (N i) k K M → ε*rate N i < income M (a i) (q i) (r i) (x i) (y i) (z i)

lemma across [Finite I] (e : Samples u v N a q T k K t)
    (p : pays u N a q r X.rep Y.rep W.rep ε k K) (g : I → Choice t) :
    ∀ᶠ n in v,∀ i,ε*rate (level N t) n ≤ income (modulus (t n))
      (column g a n i) (column g q n i) (column g r n i)
      (column g X.rep n i) (column g Y.rep n i) (column g W.rep n i) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(e.projects (g i)).eventually p] with n h
  have z := (h _ (e.band n (g i))).le
  unfold rate at z
  rw [e.scale (g i)] at z
  exact z

theorem exclude (e : Samples u v N a q T k K t)
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (ax : SigmaTables.axes P Q (pair u a q)) (wf : T.Finite) (inc : T ⊆ constants l)
    (p : X∈closureOf (carrier T a q)) (d : Y∈closureOf (carrier T a q))
    (eq : W=SigmaTables.jac P Q (variableAt u r) X Y)
    (nw : W ≠ 0) (uε : 0<ε) (o : pays u N a q r X.rep Y.rep W.rep ε k K) :
    False := by
  obtain ⟨A,hA,s,acc⟩ := e.accounts l wf inc
  obtain ⟨B,bnd⟩ := expenses (l:=e.top l) acc.small acc.pos
  obtain ⟨m,g⟩ := exists_nat_gt ((B+1)/ε)
  have j : B+1 ≤ (Fintype.card (Fin m):ℝ)*ε := by
    rw [Fintype.card_fin]
    exact ((div_lt_iff₀ uε).mp g).le
  obtain ⟨f,ai⟩ := acc.independent m
  have nx : X≠0 := by intro r; apply nw;rw [eq,r];simp [SigmaTables.jac]
  have ny : Y≠0 := by intro r; apply nw;rw [eq,r];simp [SigmaTables.jac]
  have nr : variableAt u r≠0 := mk_ne_zero.mpr
    (h.mono fun _ t => Nat.cast_ne_zero.mpr t.dst.qp.pos.ne')
  refine contradict_income (f:=fun i => pull (e.projects (f i))) (P:=rationalDer P) (Q:=rationalDer Q)
    (X:=X) (Y:=Y) (Z:=W) (R:=variableAt u r)
    (acc.rows h f nx ny nw) (rate_top (e.top l)) (source_small acc h f) ai (acc.lines h f)
    (fun i => matches_pair _ inc ax (acc.named (f i))) p d eq nr
    (e.lift f X) (e.lift f Y) (fun i => (pull_at (e.projects (f i)) r).symm)
    (e.lift f W) j bnd (across e o f)

#print axioms across
#print axioms exclude
end
end SigmaSharp
