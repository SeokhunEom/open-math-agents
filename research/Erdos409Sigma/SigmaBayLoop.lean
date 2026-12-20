import SigmaBayDivision

/-! A recurrence of the initial polynomial yields a second parameter on the same line of height at most one. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaFoam (Start Trace)
open SigmaOrbit (boundedHeight)
open SigmaGale (AtMost)
open SigmaDune (Seed)
open SigmaDenominators (nat_mem)
open Polynomial
open Real (log)
variable {J : ℕ → ℤ[X]} {C : ℕ → ℤ}
open SigmaTables (constants constantField)
open SigmaGenericPair (variableAt)
open SigmaFoam (path_small family_int)
variable {D q r : ℕ → ℕ} {F : ℕ → ℚ[X]}
open SigmaFoam (up up_eval path)
open SigmaDenominators (regular mem_regular)

structure Loop (s : Sample u x V H K p) (a : ℕ → ℕ) (J : ℕ → ℤ[X]) (h z : ℕ → ℕ) : Prop where
  start : Start s.top (origin x p) 5 a J
  gap : Dash u V h
  ahead : ∀ᶠ i in u,0< h i
  member : N u z∈SigmaDune.base s.top a
  size : AtMost s.top 1 (N u z)
  endpt : ∀ᶠ i in u,eval (z i:ℤ) (J i)=orbit x p i (h i)

theorem loop (s : Sample u x V H K p) (miss : ∀ j,¬Squarefree (x j))
    (band : ∀ᶠ i in u,InBand V H K q x p i)
    (e : N u (origin x p)∈SigmaDune.base s.top q) :
    ∃ a J h z,Loop s a J h z := by
  have t := (SigmaGale.start s (a:=q)
    (band.mono fun _ b => Nat.zero_le _ |>.trans_lt b.1) (band.mono fun _ b => b.2.1) e).1
  obtain ⟨D,d,r,J,v⟩ := SigmaFoam.normalize (x:=origin x p) t e (initial s)
  let a i := q i/D i
  obtain ⟨h,f,g,hf⟩ := returns s miss ((v.small.pair (d.small s.top)).pair (s.short.small s.top))
    (band.and v.value)
  let z i := q (f i)/D i
  refine ⟨a,J,h,z,v,g,hf.mono fun _ b => b.1,?_,?_,?_⟩
  · apply division s.top _ d r
    apply recover s v g
    filter_upwards [hf] with i u₀
    unfold orbit
    rw [←u₀.2.2.2.2]
    exact u₀.2.1.1.2.2
  · have b : ∀ᶠ i in u,0< z i ∧ z i≤ H i^(K i+16) := by
      filter_upwards [hf,SigmaGaps.shorter s.top d] with i u₀ w
      obtain ⟨_,⟨⟨k,t,_⟩,_⟩,b,l,_⟩ := u₀
      have j : H (f i)=H i := congrArg Prod.snd l
      rw [b] at k
      refine ⟨Nat.div_pos (w.trans k).le (r i),(Nat.div_le_self ..).trans (t.trans ?_)⟩
      rw [pow_add,pow_add,←s.scale,←s.scale,b,j]
    simpa [AtMost] using SigmaGale.near s (b.mono fun _ j => j.1) (b.mono fun _ j => j.2)
  filter_upwards [hf] with i u₀
  obtain ⟨_,⟨_,y⟩,_,b,r⟩ := u₀
  have j : J (f i)=J i := congrArg (fun t => t.1.1) b
  have w : D (f i)=D i := congrArg (fun t => t.1.2) b
  unfold origin at y
  rw [j,w,r] at y
  exact y

#print axioms Loop
#print axioms loop
end
end SigmaBay
