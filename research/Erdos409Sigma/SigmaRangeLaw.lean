import SigmaRangeUniform
import SigmaRangeFrame

/-! One fixed law on all of the sample-dependent subpower horizons. -/

namespace SigmaRange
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}
open SigmaReach (Slow Stage Early roundUp dyadic listed_round bucket)
variable {R P : ℕ → ℕ} {X Y : Type}
open SigmaReach (afterAt observe row startAt nextAt bounds)
open SigmaRemove (Enough)

lemma Ruling.rigid (r : Ruling A Q l k) (st : Album u N A Q)
    (eb : Dash u N b) (a : Held A Q l b)
    (w : Submodule.span (constants l) (Set.range Z)=space A Q l) :
    Rigid l (big N A Q k) k Z (point u A Q b) := by
  intro x y h t n f g v d
  have pa := (st.entry eb).mono fun _ z => z.1
  have pq := (st.entry eb).mono fun _ z => z.2.1
  obtain ⟨c,m,q,e⟩ := SigmaTableFactor.rigidity (l:=l)
    (integral st l (w.le f.1)) (integral st l (w.le g.1)) pa pq h n
  have j : (point u A Q b).2≠0 := SigmaPlace.prime_nz pq
  have i : x.1=(point u A Q b).1/c^2 := by
    apply (eq_div_iff (pow_ne_zero 2 q)).mpr
    apply mul_right_cancel₀ (pow_ne_zero 2 j)
    rw [mul_assoc,←mul_pow]
    exact (congrArg (fun z => x.1*z^2) e.symm).trans h
  have u₀ : c=1 := by
    apply r b eb a y.1 y.2 c m (w.le v.1) (w.le d.1)
    refine ⟨q,?_,?_,?_,v.2,d.2⟩
    · change Step ((point u A Q b).1/c^2) (c*variableAt _ _) _ _
      rw [←i,←e]
      exact t
    · exact i ▸ f.2
    · exact e ▸ g.2
  apply Prod.ext
  · simpa only [u₀,one_pow,div_one] using i
  simpa only [u₀,one_mul] using! e

lemma Frame.source (f : Frame A Q l Z) (st : Album u N A Q) (kn : 2≤k) :
    Source l (big N A Q k) k Z :=
  ⟨f.li,fun _ => high st l (f.holds _),by omega,st.size kn⟩

lemma Frame.law (f : Frame A Q l Z) (st : Album u N A Q) (kn : 2≤k)
    (r : Ruling A Q l k) (g : Dash u N G) :
    Law l (big N A Q k) G k Z A Q := by
  have eb (b : ℕ → ℕ) (m : ∀ᶠ i in u,b i < G i) : Dash u N b :=
    g.mono (m.mono fun _ e => e.le)
  refine ⟨f.source st kn,f.inside st (by omega) (const st.top 0) (initial A Q l),
    fun b m => (eb b m).small l,?_,?_⟩
  · intro b m
    exact ⟨SigmaDouble.nat_small l (st.caps (eb b m)).1,
      SigmaDouble.nat_small l (st.caps (eb b m)).2⟩
  intro b m x y
  have h : Held A Q l b := ⟨contain (f.basis.le x),contain (f.basis.le y)⟩
  have e := eb b m
  have j := h.succ st e
  refine ⟨f.inside st (by omega) (e.succ l) j,f.inside st (by omega) ((e.succ l).succ l) (j.succ st (e.succ l)),
    st.edge e,st.edge (e.succ l),?_,r.rigid st (e.succ l) j f.basis⟩
  intro w
  apply (st.independent (e.succ l) l).transcendental false
  exact isAlgebraic_algebraMap (⟨_,SigmaTables.plain_le l plain w⟩ : Tables l)

#print axioms Ruling.rigid
#print axioms Frame.source
#print axioms Frame.law
end
end SigmaRange
