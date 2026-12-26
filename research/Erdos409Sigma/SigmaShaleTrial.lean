import SigmaShaleData

/-! Lift three successive numerical cuts to a single equality in rationals,
retaining room for all four denominators. -/

namespace SigmaShale
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}

variable [Fintype I]

variable {n P U₀ s R : ℕ → ℕ}
open SigmaRobin (Two Witness Side)

lemma adjust4 (p : 16≤ m) (V : ℕ → ℕ) (i : ℕ) :
    width (2*m) V i^4≤ low m V i := by
  have h : width (2*m) V i^2≤ width m V i := by
    apply (Nat.le_nthRoot_iff (by omega : m≠0)).mpr
    rw [←pow_mul]
    exact Nat.pow_nthRoot_le (.inl (by omega))
  rw [show 4=2*2 by decide,pow_mul]
  exact Nat.pow_le_pow_left h 2

omit [Fintype I] in
lemma at_rep {X Y W R : U u} (h : X*(Y*W*R)^2=N u a*N u q^2) :
    ∀ᶠ i in u,X.rep i*(Y.rep i*W.rep i*R.rep i)^2=(a i:ℚ)*q i^2 := by
  rw [←mk_rep X,←mk_rep Y,←mk_rep W,←mk_rep R,N,N,←map_mul,←map_mul,
    ←map_pow,←map_mul,←map_pow,←map_mul] at h
  exact mk_eq_mk.mp h

lemma trial_three (w : Trial u V m T Z e) (t : Trial u V m T Z f) (y : Trial u V m T Z g)
    (h : (state Z e).1*(state Z e).2^2=N u a*N u (fun i => q i*r i*s i)^2)
    (i : (state Z f).1*(state Z f).2^2=(state Z e).1)
    (j : (state Z g).1*(state Z g).2^2=(state Z f).1)
    (b : 16≤ m) (v : ∀ᶠ i in u,(a i).Prime ∧ (q i).Prime ∧ (r i).Prime ∧ (s i).Prime) :
    Narrow u (width m V) ((state Z e).2/N u q) ∨
      Narrow u (width m V) ((state Z e).2/N u r) ∨
      Narrow u (width m V) ((state Z e).2/N u s) := by
  have z : (state Z g).1*((state Z e).2*(state Z f).2*(state Z g).2)^2=
      N u a*N u (fun i => q i*r i*s i)^2 := by rw [←h,←i,←j];ring
  change Narrow u (width m V) ((state Z e).2/SigmaGenericPair.variableAt u q) ∨
    Narrow u (width m V) ((state Z e).2/SigmaGenericPair.variableAt u r) ∨
    Narrow u (width m V) ((state Z e).2/SigmaGenericPair.variableAt u s)
  rw [SigmaPin.narrow (SigmaPin.division (q:=q)),SigmaPin.narrow (SigmaPin.division (q:=r)),
    SigmaPin.narrow (SigmaPin.division (q:=s)),←Ultrafilter.eventually_or,←Ultrafilter.eventually_or]
  filter_upwards [at_rep z,y.fst,w.snd,t.snd,y.snd,Ultrafilter.eventually_not.mpr w.large,
    Ultrafilter.eventually_not.mpr t.large,Ultrafilter.eventually_not.mpr y.large,v]
    with i h d e g j n o c p
  exact three p.1 p.2.1 p.2.2.1 p.2.2.2 h d e g j (adjust4 b V i) n o c

lemma trial_two (w : Trial u V m T Z e) (t : Trial u V m T Z f) (y : Trial u V m T Z g)
    (h : (state Z e).1*(state Z e).2^2=N u a*N u (fun i => q i*r i)^2)
    (i : (state Z f).1*(state Z f).2^2=(state Z e).1)
    (j : (state Z g).1*(state Z g).2^2=(state Z f).1)
    (b : 16≤ m) (v : ∀ᶠ i in u,(a i).Prime ∧ (q i).Prime ∧ (r i).Prime) : False := by
  have z : (state Z g).1*((state Z e).2*(state Z f).2*(state Z g).2)^2=
      N u a*N u (fun i => q i*r i)^2 := by rw [←h,←i,←j];ring
  suffices ∀ᶠ _ in (u : Filter ℕ),False from this.exists.choose_spec
  filter_upwards [at_rep z,y.fst,w.snd,t.snd,y.snd,Ultrafilter.eventually_not.mpr w.large,
    Ultrafilter.eventually_not.mpr t.large,Ultrafilter.eventually_not.mpr y.large,v]
    with i h d e g j n o c p
  exact two p.1 p.2.1 p.2.2 h d e g j (adjust4 b V i) n o c

#print axioms adjust4
#print axioms at_rep
#print axioms trial_three
#print axioms trial_two

end
end SigmaShale

