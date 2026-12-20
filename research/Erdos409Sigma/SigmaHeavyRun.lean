import SigmaHeavyShape

/-! Extract a finite prime-pair chain from a run of simple values. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

lemma chain (s : Chain x) (u : ∀ j≤ L,Simple (x (b+j))) :
    ∃ a q,SigmaRoute.Chain 0 (x (b+L)) L a q := by
  have z (i : ℕ) : ∃ a q : ℕ,i≤ L →
      a.Prime ∧ q.Prime ∧ a≠q ∧ q%3=2 ∧ x (b+i)=a*q^2 := by
    by_cases h : i≤ L
    · obtain ⟨a,q,v⟩ := u i h
      exact ⟨a,q,fun _ => v⟩
    exact ⟨0,0,fun y => (h y).elim⟩
  choose a q row using z
  refine ⟨a,q,fun i h => ?_,fun i h => ?_⟩
  · obtain ⟨p,r,y,t,e⟩ := row i h
    exact ⟨p,r,y,t,p.pos,r.pos,e ▸ s.inc.monotone (Nat.add_le_add_left h b)⟩
  obtain ⟨p,r,y,_,e⟩ := row i h.le
  have cp := (Nat.coprime_primes p r).mpr y
  have f := (row (i+1) h).2.2.2.2
  rw [←f,←add_assoc,s.edge,e,step_formula p r cp]

lemma rough (s : Chain x) (h : i< L) (r : M*(x (b+L)-x b)< x b) :
    Rough M (x (b+i)) := by
  intro q g v
  by_contra! t
  have a := s.inc.monotone (show b≤ b+i by omega)
  have y := s.inc.monotone (show b+i+1≤ b+L by omega)
  have f := gain_of_dvd (s.gt _) (s.inc (Nat.lt_succ_self _)) (s.edge _) g v
  exact r.not_ge (a.trans (f.trans (Nat.mul_le_mul t (tsub_le_tsub y a))))

theorem interval (d : ℕ) (e : 0< d) :
    ∃ T : ℕ,∀ L≥ T,∀ M≥3,∀ x : ℕ → ℕ,Chain x → ∀ b : ℕ,
      x (b+(L+2))≤ L^d → M*(x (b+(L+2))-x b)< x b →
      ∃ i≤ L,Deep M (x (b+i)) := by
  obtain ⟨T,t⟩ := SigmaRoute.length d e
  refine ⟨T,fun L g M p x s b c w => ?_⟩
  by_contra! no
  obtain ⟨a,q,h⟩ := chain (b:=b) (L:=L) s fun j r =>
    (shape s (b+j) p (rough s (by omega) w) (by
      rw [add_assoc];exact rough s (by omega) w)).resolve_right (no j r)
  exact t L g a q (h.shrink le_rfl ((s.inc.monotone (by omega)).trans c) le_rfl)

#print axioms chain
#print axioms rough
#print axioms interval
end
end SigmaHeavy
