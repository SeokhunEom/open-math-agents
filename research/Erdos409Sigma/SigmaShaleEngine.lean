import SigmaShaleAlign
import SigmaHarbourExtend
import SigmaCairnPath

/-! Three causal queries per input row, with a common real witness for
the signs and the usual prime-adic witnesses for denominators. -/

namespace SigmaHolm
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open scoped Classical
open SigmaForecast (Vec Duo Machine readAt)
open SigmaShale (Fits Layout Root first second third)
open SigmaHarbourPacket (Round rows)
open SigmaIndex (Ratio)
open SigmaCairn (Clear Mark Path View keep cut Model)
open SigmaSwan (Guard)
variable {d k L n j i p a q b r c s : ℕ} {I : Type} [Fintype I]
variable {C : Machine I d} {W X Y O : Vec I} {e f g : Duo I}
variable {D E : ℕ → Duo I} {x : ℕ → ℕ}

structure Engine (I : Type) (d : ℕ) where
  low : ℕ
  rule : Machine I d
  seed : Vec I
  mark : I → ℝ

variable {M : Engine I d}

def input (M : Engine I d) (D : ℕ → Duo I) : ℕ → Vec I
  | 0 => M.seed
  | j+1 => SigmaHarbourPacket.next M.rule (D (3*j)) (D (3*j+1)) (D (3*j+2))

def Engine.query (M : Engine I d) (D : ℕ → Duo I) (i : ℕ) :=
  let A := input M D (i/3)
  if i%3=0 then first M.low M.rule A else
    if i%3=1 then second M.low M.rule A (D (3*(i/3))) else
      third M.low M.rule A (D (3*(i/3))) (D (3*(i/3)+1))

def Engine.model (M : Engine I d) : Model I :=
  ⟨M.rule.box,M.low,M.mark,M.query⟩

lemma prior (M : Engine I d) (D : ℕ → Duo I) (h : 3*j≤ i) :
    input M (cut D i) j=input M D j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [input,input,cut,cut,cut,ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]

lemma ask₁ (M : Engine I d) (D : ℕ → Duo I) (j : ℕ) :
    M.model.ask D (3*j)=first M.low M.rule (input M D j) := by
  change M.query (cut D (3*j)) _ = _
  simp only [Engine.query,show 3*j/3=j by omega,ite_eq_left (show 3*j%3=0 by omega),
    prior M D (le_refl _)]

lemma ask₂ (M : Engine I d) (D : ℕ → Duo I) (j : ℕ) :
    M.model.ask D (3*j+1)=second M.low M.rule (input M D j) (D (3*j)) := by
  change M.query (cut D (3*j+1)) _ = _
  simp only [Engine.query,show (3*j+1)/3=j by omega,
    ite_eq_right (show ¬(3*j+1)%3=0 by omega),ite_eq_left (show (3*j+1)%3=1 by omega),
    prior M D (Nat.le_succ (3*j))]
  rw [cut,ite_eq_left (Nat.lt_succ_self _)]

lemma ask₃ (M : Engine I d) (D : ℕ → Duo I) (j : ℕ) :
    M.model.ask D (3*j+2)=third M.low M.rule (input M D j) (D (3*j)) (D (3*j+1)) := by
  change M.query (cut D (3*j+2)) _ = _
  simp only [Engine.query,show (3*j+2)/3=j by omega,
    ite_eq_right (show ¬(3*j+2)%3=0 by omega),ite_eq_right (show ¬(3*j+2)%3=1 by omega),
    prior M D (show 3*j≤3*j+2 by omega)]
  rw [cut,cut,ite_eq_left (by omega),ite_eq_left (by omega)]

def Run (M : Engine I d) (X : Vec I) (x : ℕ → ℕ) (D : ℕ → Duo I) (n : ℕ) :=
  ∀ j< n,Round M.low M.rule (input M D j) X (x j) (x (j+1)) (D (3*j)) (D (3*j+1)) (D (3*j+2))

def Slot (M : Engine I d) (X : Vec I) (D : ℕ → Duo I) (i : ℕ) :=
  View M.low (D i) X ∧
  (∃ q : ℕ,form (D i).2 X=q ∧ Root M.low q) ∧
  ∃ t,Ratio M.low (D i) (M.model.ask D i) t

lemma middle (v : Layout L n b q c r a s) : Clear L c := by
  have z := SigmaCrane.prime v.base v.large
  rcases v.tail with e|e
  · rwa [e.1]
  rw [e]
  exact z.mul (SigmaCrane.prime v.three.1 v.three.2).square

lemma companion (v : Layout L n b q c r a s) : Clear L b := by
  have z := middle v
  rcases v.shape with e|e
  · rwa [e.1]
  rw [e]
  exact z.mul (SigmaCrane.prime v.two.1 v.two.2).square

lemma Run.slots (h : Run M X x D n) (w : i<3*n) : Slot M X D i := by
  let j := i/3
  have y := h j (by unfold j;omega)
  obtain ⟨b,q,c,r,a,s,t,e,f,g⟩ := y.actual
  rcases show i=3*j ∨ i=3*j+1 ∨ i=3*j+2 by unfold j;omega with z|z|z
  · rw [z,Slot,ask₁]
    exact ⟨⟨b,q,companion t,t.one.1,t.one.2,e⟩,⟨q,e.2,t.one⟩,y.fits.1⟩
  · rw [z,Slot,ask₂]
    exact ⟨⟨c,r,middle t,t.two.1,t.two.2,f⟩,⟨r,f.2,t.two⟩,y.fits.2.1⟩
  rw [z,Slot,ask₃]
  exact ⟨⟨a,s,SigmaCrane.prime t.base t.large,t.three.1,t.three.2,g⟩,⟨s,g.2,t.three⟩,y.fits.2.2⟩

lemma Run.keep (h : Run M X x D n) : keep D (3*n) X := by
  intro i v
  obtain ⟨a,q,_,_,_,e,f⟩ := (h.slots v).1
  exact ⟨⟨a,by rw [Int.cast_natCast,e]⟩,q,by rw [Int.cast_natCast,f]⟩

#print axioms Engine
#print axioms input
#print axioms Engine.query
#print axioms Engine.model
#print axioms prior
#print axioms ask₁
#print axioms ask₂
#print axioms ask₃
#print axioms Run
#print axioms Slot
#print axioms middle
#print axioms companion
#print axioms Run.slots
#print axioms Run.keep

end
end SigmaHolm

