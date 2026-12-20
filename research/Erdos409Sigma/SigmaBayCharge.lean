import SigmaBayBudget

/-! The sampled increase over every subpower horizon consumes only a subpower fraction of the level in normalized units. -/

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

abbrev price (V p m x : ℕ → ℕ) i := SigmaGaps.charge (V i) (x (p i)) (x (p i+m i))
abbrev slot (V p x : ℕ → ℕ) i := SigmaGaps.locate (V i) (x (p i))
abbrev tag (p m x : ℕ → ℕ) i := (m i,p i%m i,Nat.log 2 (x (p i)))

lemma charge (s : Sample u x V H K p) (g : Dash u V m) (a : ∀ᶠ i in u,0< m i) :
    Dash u V (price V p m x) := by
  have r : Dash u V (fun i => p i%m i) := g.mono (a.mono fun _ h => (Nat.mod_lt _ h).le)
  have d : Dash u V (fun i => Nat.log 2 (x (p i))) := by
    apply (fromSlow s.top (SigmaReach.logs 6)).mono
    filter_upwards [s.runs] with i h
    exact (Nat.log_mono_right h.height.2).trans (Nat.le_succ _)
  have z : Small u V plain (tag p m x) := (g.small s.top).pair ((r.small s.top).pair (d.small s.top))
  have f (i j : ℕ) (e : V i=V j) (h : tag p m x i=tag p m x j) (k : p i< p j) :
      slot V p x i+price V p m x i≤ slot V p x j := by
    obtain ⟨b,c⟩ := Prod.mk.inj h
    obtain ⟨y,t⟩ := Prod.mk.inj c
    rw [←b] at y
    have w : p i+m i≤ p j := Nat.ModEq.add_le_of_lt y k
    unfold slot price
    rw [←e]
    exact SigmaGaps.ordered (zero_lt_one.trans (s.chain.gt _))
      (s.chain.inc.monotone (Nat.le_add_right _ _)) (s.chain.inc.monotone w) t
  apply SigmaGaps.spread (P:=fun _ => True) (C:=2) (y:=slot V p x) s.top s.full z
  · intro i j _ _ e h a
    rcases lt_or_gt_of_ne (show p i≠p j from fun q => a (s.inject i j e q)) with t|t
    · exact .inl (f i j e h t)
    exact .inr (f j i e.symm h.symm t)
  filter_upwards [s.top.eventually (eventually_gt_atTop 0)] with i h
  exact ⟨trivial,SigmaGaps.area h⟩

#print axioms price
#print axioms slot
#print axioms tag
#print axioms charge
end
end SigmaBay
