import SigmaShaleTriple
import SigmaShaleWindow

/-! An aligned triple for each observed state in the ninth-power window. -/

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

lemma agrees (w : ∀ᶠ i in u,Three (low m V i) (C i) (A i))
    (y : ∀ᶠ i in u,∃ t,Ratio (low m V i) (e i) (guess m V C A i) t)
    (z : ∀ᶠ i in u,SigmaRobin.Fits (low m V i) (C i) (e i).1 (f i) (g i)) :
    ∀ᶠ i in u,Fits (low m V i) (C i) (A i) (e i) (f i) (g i) := by
  filter_upwards [w,y,z] with i p t h
  rw [Fits,second,ite_eq_left p,third,ite_eq_left p]
  exact ⟨t,h⟩

lemma order (h : Plan l x p T k m Z C) (b : N u (current x p j.val)∈span l Z)
    (v : Reads l Z A (current x p j.val))
    (z : ∀ᶠ i in u,Triple (low m V i) (current x p j.val i) (a i) (q i) (r i) (s i))
    (d : Narrow u (width m V) ((state Z (guess m V C A)).2/N u q)) :
    Aligned l m Z C A (current x p j.val) := by
  obtain ⟨e,t⟩ := head h b z
  obtain ⟨f,g,w⟩ := tail h b z
  obtain ⟨f',g',w'⟩ := tail h b (z.mono fun _ y => y.flip)
  have p := enough h b v z
  obtain ⟨i,_,_,j,_,_⟩ := trials h v.1 p
  have y := i.matching h t.actual (t.member h)
    (j.trans (SigmaRobin.square (a:=co a r s) (q:=q) v (z.mono fun _ y => y.factor))) t.prime d
  rcases SigmaRobin.orient w w' h t.actual.1.1
      (t.actual.1.2.trans (SigmaRobin.mul a (fun i => r i*s i) u)) (z.mono fun _ y => y.base)
      with k|k
  · exact ⟨e,f,g,_,q,_,r,a,s,t.actual,w.first.actual,w.next.actual,
      z.mono fun _ y => y.layout,agrees p y k⟩
  exact ⟨e,f',g',_,q,_,s,a,r,t.actual,w'.first.actual,w'.next.actual,
    z.mono fun _ y => y.back,agrees p y k⟩

lemma long (h : Plan l x p T k m Z C) (b : N u (current x p j.val)∈span l Z)
    (v : Reads l Z A (current x p j.val))
    (z : ∀ᶠ i in u,Triple (low m V i) (current x p j.val i) (a i) (q i) (r i) (s i)) :
    Aligned l m Z C A (current x p j.val) := by
  have p := enough h b v z
  obtain ⟨x,y,t,j,k,i⟩ := trials h v.1 p
  have c := SigmaRobin.square (a:=a) (q:=fun i => q i*r i*s i) v (z.mono fun _ y => y.eq)
  rcases trial_three x y t (j.trans c) k i h.size (q:=q) (r:=r) (s:=s)
      (z.mono fun _ p => ⟨p.base,p.one.1,p.two.1,p.three.1⟩) with u₁|u₂|u₃
  · exact order h b v z u₁
  · exact order h b v (z.mono fun _ y => y.swap) u₂
  exact order h b v (z.mono fun _ y => y.flip.swap) u₃

open SigmaRobin (Lone Both)
open SigmaHeavy (Rough Simple Balanced)

theorem align (w : Window u V x p m) (h : Plan l x p T k m Z C)
    (j : Offset u V) (y : Reads l Z A (current x p j.val)) :
    Aligned l m Z C A (current x p j.val) := by
  have s := h.descend y (w.high j)
  let n := current x p j.val
  have d : ∀ᶠ i in u,((∃ a q,Lone (low m V i) (n i) a q) ∨
      ∃ a q r,Both (low m V i) (n i) a q r) ∨
      ∃ a q r s,Triple (low m V i) (n i) a q r s := by
    filter_upwards [w.rows j] with i e
    obtain ⟨b,t,g,v⟩ := e
    rcases v with m|m|m
    · exact .inl (SigmaRobin.shape (B:=b^9) ⟨g,.inl m⟩ t)
    · exact .inl (SigmaRobin.shape ⟨g,.inr m⟩ t)
    obtain ⟨a,q,r,s,p⟩ := m
    exact .inr ⟨a,q,r,s,p.pa,t.trans_lt p.la,⟨p.pq,t.trans_lt p.lq⟩,
      ⟨p.pr,t.trans_lt p.lr⟩,⟨p.ps,t.trans_lt p.ls⟩,p.eq,p.aq,p.ar,p.as₀⟩
  rcases Ultrafilter.eventually_or.mp d with z|z
  · apply shorter h y
    rcases Ultrafilter.eventually_or.mp z with a₀|b
    · choose! a q t using fun i (g : ∃ a q,Lone (low m V i) (n i) a q) => g
      exact SigmaRobin.lone h s y (a:=a) (q:=q) (a₀.mono t)
    choose! a q r t using fun i (g : ∃ a q r,Both (low m V i) (n i) a q r) => g
    exact SigmaRobin.both h s y (a:=a) (q:=q) (r:=r) (b.mono t)
  choose! a q r s₁ t using fun i (g : ∃ a q r s,Triple (low m V i) (n i) a q r s) => g
  exact long h s y (a:=a) (q:=q) (r:=r) (s:=s₁) (z.mono t)

#print axioms agrees
#print axioms order
#print axioms long
#print axioms align

end
end SigmaShale

