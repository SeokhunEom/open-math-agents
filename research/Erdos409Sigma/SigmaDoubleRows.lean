import SigmaDoubleQuotients

/-! The chosen entries are valid prime steps and inherit every profitable offer. -/

namespace SigmaDouble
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

lemma Samples.band (e : Samples u v N a q T k K t) (n) (f : Choice t) :
    Band (N (index t f n)) k K (modulus (t n)) := (e.uniform n).band (f n)

lemma Accounts.rows [Finite I] (p : Accounts e l s)
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)) (g : I → Choice t)
    (nx : X≠0) (ny : Y≠0) (nw : W≠0) :
    Rows v (modulus ∘ t) s (column g a) (column g q) (shifted g a q) (column g b)
      (column g r) (column g X.rep) (column g Y.rep) (column g W.rep) := by
  apply p.pos.and
  apply eventually_all.mpr
  intro i
  filter_upwards [(e.projects (g i)).eventually (h.and ((away nx).and
    ((away ny).and (away nw))))] with n hn
  obtain ⟨u',x,y,z⟩ := hn
  have m := e.band n (g i)
  have mp := Nat.zero_lt_of_lt m.pos
  have ap : 0<column g a n i := u'.src.ap.pos
  refine ⟨mp,ap,u'.src.qp.pos,?_,u'.dst.ap.pos,u'.dst.qp.pos,?_,u'.unit_b.2.symm,x,y,z⟩
  · apply Nat.pos_of_ne_zero
    intro w
    have f := e.equation g n i
    rw [w,mul_zero] at f
    omega
  exact (u'.dst.qp.coprime_iff_not_dvd.mpr fun d =>
    (m.upper.trans_lt u'.dst.lq).not_ge (Nat.le_of_dvd mp d)).symm

lemma Samples.reward [Finite I] (e : Samples u v N a q T k K t)
    (p : profitable u N a q r X.rep Y.rep W.rep ε k K) (g : I → Choice t) :
    ∀ᶠ n in v,∀ i,ε*rate (level N t) n ≤ SigmaDouble.reward (modulus (t n))
      (column g a n i) (column g q n i) (column g r n i)
      (column g X.rep n i) (column g Y.rep n i) (column g W.rep n i) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(e.projects (g i)).eventually p] with n h
  have z := (h _ (e.band n (g i))).le
  unfold rate at z
  rw [e.scale (g i)] at z
  exact z

#print axioms Samples.band
#print axioms Accounts.rows
#print axioms Samples.reward
end
end SigmaDouble
