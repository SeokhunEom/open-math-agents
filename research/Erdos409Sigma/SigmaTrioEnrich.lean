import SigmaTrioMissing

/-! At most one disjoint block can be lost at each exceptional fourth-power state. -/

namespace SigmaTrio
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaQuarticMark (Step Start)
variable {q r y t c w : ℕ}
variable {S : Finset ℕ} {W : Finset (ℕ × ℕ)}

lemma disjoint (p : u< L) (q : v< L) (z : c+i*L+u=c+j*L+v) : i=j := by
  by_contra l
  rcases lt_or_gt_of_ne l with h|h
  · have b := Nat.mul_le_mul_right L h
    rw [Nat.succ_mul] at b
    omega
  have b := Nat.mul_le_mul_right L h
  rw [Nat.succ_mul] at b
  omega

lemma recover (s : Chain x) (m : 3≤ M) (y : B^d≤ M^(d+1))
    (w : ∀ z,Start M d z → z∈W)
    (a : ∀ j∈S,Patch M B H x (c+j*(3*H+3)) ∧ ¬Rich M B H x (c+j*(3*H+3)))
    (v : ∀ j∈S,x (c+j*(3*H+3)+(3*H+1))≤ M^7) : S.card≤ W.card := by
  have t (j) (h : j∈S) : ∃ i<3*H+3, ∃ z∈W,x (c+j*(3*H+3)+i)=z.1*z.2^4 := by
    obtain ⟨i,g,z,f,e⟩ := missing s m (a j h).1 (v _ h) y (a j h).2
    exact ⟨i,g,z,w _ f,e⟩
  have g (j) (h : j∈S) : ∃ i z,i<3*H+3 ∧ z∈W ∧ x (c+j*(3*H+3)+i)=z.1*z.2^4 := by
    obtain ⟨i,p,z,f,e⟩ := t j h
    exact ⟨i,z,p,f,e⟩
  choose! l z e using g
  refine card_le_card_of_injOn z (fun i h => (e i h).2.1) ?_
  intro i h j k q
  apply disjoint (c:=c) (e i h).1 (e j k).1
  apply s.inc.injective
  rw [(e i h).2.2,(e j k).2.2,q]

theorem enrich (s : Chain x) (m : 3≤ M) (y : B^d≤ M^(d+1))
    (w : ∀ z,Start M d z → z∈W) (k : 2*W.card≤ M)
    (e : SigmaHeavy.Many M B H x b n) (t : x n≤ M^7) : Many M B H x b n := by
  obtain ⟨c,r,v,p⟩ := e
  refine ⟨c,r,v,?_⟩
  let G (i : ℕ) := Rich M B H x (c+i*(3*H+3))
  let A := (range (2*M)).filter fun i => Patch M B H x (c+i*(3*H+3))
  let D := A.filter fun j => ¬G j
  have h : D.card≤ W.card := by
    refine recover (c:=c) (H:=H) s m y w ?_ ?_
    · intro j hj
      obtain ⟨a,g⟩ := mem_filter.mp hj
      exact ⟨(mem_filter.mp a).2,g⟩
    intro j hj
    have u := mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1
    have q := Nat.mul_le_mul_right (3*H+3) u
    rw [Nat.succ_mul] at q
    exact (s.inc.monotone (by omega)).trans t
  have g := card_le_card (show A.filter G ⊆ (range (2*M)).filter G from
    filter_subset_filter _ (filter_subset _ _))
  have f : (A.filter G).card+D.card=A.card := card_filter_add_card_filter_not G
    (s:=A)
  change M< A.card at p
  change M<2*((range (2*M)).filter G).card
  omega

#print axioms disjoint
#print axioms recover
#print axioms enrich
end
end SigmaTrio
