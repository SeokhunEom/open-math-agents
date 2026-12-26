import SigmaShaleSelect

/-! Slot alignment for the shape with three square factors. The first
factor is determined by simultaneous clearing of the three trial roots.
The remaining two allow the usual two orderings. -/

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

structure Triple (L n a q r s : ℕ) : Prop where
  base : a.Prime
  large : L< a
  one : Root L q
  two : Root L r
  three : Root L s
  eq : n=a*(q*r*s)^2
  coprime : a≠q ∧ a≠r ∧ a≠s

section
variable {L n a q r s : ℕ}

lemma Triple.swap (z : Triple L n a q r s) : Triple L n a r q s :=
  ⟨z.base,z.large,z.two,z.one,z.three,by rw [z.eq,mul_comm q],
    z.coprime.2.1,z.coprime.1,z.coprime.2.2⟩

lemma Triple.flip (z : Triple L n a q r s) : Triple L n a q s r :=
  ⟨z.base,z.large,z.one,z.three,z.two,by rw [z.eq];ring,
    z.coprime.1,z.coprime.2.2,z.coprime.2.1⟩

lemma Triple.factor (z : Triple L n a q r s) : n=a*(r*s)^2*q^2 := by rw [z.eq];ring

lemma Triple.layout (z : Triple L n a q r s) :
    Layout L n (a*(r*s)^2) q (a*s^2) r a s :=
  ⟨z.base,z.large,z.one,z.two,z.three,z.factor,.inr (by ring),.inr rfl,z.coprime⟩

lemma Triple.back (z : Triple L n a q r s) :
    Layout L n (a*(r*s)^2) q (a*r^2) s a r := by
  rw [mul_comm r s]
  exact z.flip.layout

end

abbrev co (a r s : ℕ → ℕ) : ℕ → ℕ := fun i => a i*(r i*s i)^2

lemma head (h : Plan l x p T k m Z C) (b : N u (current x p j.val)∈span l Z)
    (z : ∀ᶠ i in u,Triple (low m V i) (current x p j.val i) (a i) (q i) (r i) (s i)) :
    ∃ e,Witness l m Z e (co a r s) q := by
  apply SigmaRobin.witness h b
  filter_upwards [z] with i g
  rw [g.factor]
  exact ⟨g.one.1,g.one.2,dvd_mul_right _ _,
    dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _⟩

lemma tail (h : Plan l x p T k m Z C) (b : N u (current x p j.val)∈span l Z)
    (z : ∀ᶠ i in u,Triple (low m V i) (current x p j.val i) (a i) (q i) (r i) (s i)) :
    ∃ f g,Side l m Z f g a r s := by
  have d : ∀ᶠ i in u,current x p j.val i=a i*s i^2*r i^2*q i^2 :=
    z.mono fun i g => by rw [g.eq];ring
  obtain ⟨f,t⟩ := SigmaRobin.witness h b (a:=fun i => a i*s i^2) (q:=r) (by
    filter_upwards [z,d] with i g t
    rw [t]
    exact ⟨g.two.1,g.two.2,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _) _⟩)
  obtain ⟨g,y⟩ := SigmaRobin.witness h b (a:=a) (q:=s) (by
    filter_upwards [z,d] with i g t
    rw [t]
    exact ⟨g.three.1,g.three.2,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _) _) _⟩)
  exact ⟨f,g,t,y⟩

lemma enough (h : Plan l x p T k m Z C) (b : N u (current x p j.val)∈span l Z)
    (v : Reads l Z A (current x p j.val))
    (z : ∀ᶠ i in u,Triple (low m V i) (current x p j.val i) (a i) (q i) (r i) (s i)) :
    ∀ᶠ i in u,Three (low m V i) (C i) (A i) := by
  obtain ⟨e,t⟩ := head h b z
  obtain ⟨f,g,w⟩ := tail h b z
  have p := t.test h v.1 (SigmaRobin.square (a:=co a r s) (q:=q) v (z.mono fun _ y => y.factor))
  have j := w.two h t.actual.1.1
    (t.actual.1.2.trans (SigmaRobin.mul a (fun i => r i*s i) u))
  exact (p.and j).mono fun i t => ⟨e i,t⟩

#print axioms Triple
#print axioms Triple.swap
#print axioms Triple.flip
#print axioms Triple.factor
#print axioms Triple.layout
#print axioms Triple.back
#print axioms co
#print axioms head
#print axioms tail
#print axioms enough

end
end SigmaShale

