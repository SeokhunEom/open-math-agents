import SigmaFrithAll

/-! Propagation over a single broad seed for all rows of SigmaFrith.
In a three-prime step the product bound alone gives the height estimates required
by the argument of SigmaDune. -/

namespace SigmaBar
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaGenericPair (variableAt)
open IntermediateField hiding normal
open SigmaTables (constantField)
open SigmaReef (Triples Single)
open SigmaQuota (lower)
open SigmaCargo (normal normal_swap one)
open SigmaDune (Seed base Outside acl_base)
open SigmaSail (All)
open SigmaFrith (Row Possible)
variable {u : Ultrafilter ℕ} {M t x a c q r y b : ℕ → ℕ} {l : Tendsto M u atTop}

lemma positive {b c t : ℕ} (h : Possible b c t) : 0< c := by
  obtain ⟨a,q,r,y,g,e⟩ := h
  have r₀ : 0< r := e.pr.elim (fun k => k.symm ▸ Nat.one_pos) (fun j => j.pos)
  rw [e.input]
  exact Nat.mul_pos e.pa.pos (pow_pos (Nat.mul_pos e.pq.pos r₀) 2)

lemma size {M n t : ℕ} (h : Possible M n t) : n≤ M^8 := by
  obtain ⟨a,q,r,y,b,w⟩ := h
  rcases w.path with ⟨f,g⟩|g|⟨g,_⟩
  · rw [w.input,f,mul_one]
    simpa only [one_mul] using g.cap
  · rw [g.eq]
    exact g.cap
  rw [w.input]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans g.cap

theorem no_fresh (s : Seed l t)
    (p : Triples u 8 M q a r y b) (z : SigmaFerry.Fresh (base l t) a q r) : False := by
  have g := SigmaLagoon.step p
  have d : (SigmaLookup.Base l : Set (U u)) ⊆ base l t :=
    fun _ e => lower (constantField l) _ (SigmaTables.initial l e)
  obtain ⟨w,n,D,ε,f,v,k,u₁⟩ := SigmaFerry.active g l d z
  have m : ∀ᶠ i in u,q i< M i^6 := by
    filter_upwards [p] with i u'
    have e := u'.cell
    exact SigmaDune.below (show 1< M i by have := e.level;omega) ((Nat.le_mul_of_pos_left _ e.ap).trans
      ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))
  exact s.closed (q:=q) (g.pq.mono fun _ e => e.pos) m k ⟨w,n,k.le,D,f,v,u₁⟩

theorem triple (s : Seed l t)
    (p : Triples u 8 M q a r y b) (h : normal u q a r∈base l t)
    (dep : N u r∈SigmaQuota.line (base l t) (N u q)) :
    N u a∈base l t ∧ N u q∈base l t ∧ N u r∈base l t ∧ N u b*N u y^2∈base l t := by
  have a₁ : N u a∈base l t := by
    by_contra n
    have q₀ : N u q∉base l t := fun e => n (s.left p.swap ((normal_swap u q a r) ▸ h) e).2
    have r₀ : N u r∉base l t := fun e => n (s.left p h e).2
    exact no_fresh s p ⟨le_acl _ h,dep,by rwa [acl_base],by rwa [acl_base],by rwa [acl_base]⟩
  obtain ⟨q₁,r₁⟩ := s.paired p h a₁
  refine ⟨a₁,q₁,r₁,?_⟩
  rw [←(SigmaLagoon.step p).eq,SigmaContact.output,SigmaContact.G,SigmaContact.G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

theorem process (s : Seed l t)
    (g : ∀ᶠ i in u,Row (M i) (x i) (c i) (a i) (q i) (r i) (y i) (b i))
    (p : N u x∈base l t) :
    N u a∈base l t ∧ N u q∈base l t ∧ N u r∈base l t ∧ N u c∈base l t := by
  rw [N_eq (g.mono fun _ e => e.output),SigmaRank.eval_state]
  have e : normal u q a r∈base l t := by
    rw [N_eq (g.mono fun _ h => h.input)] at p
    simpa only [normal,sq,N_mul] using p
  rcases Ultrafilter.eventually_or.mp (g.mono fun _ e => e.path) with h|h
  · have m : N u r=1 := (N_eq (S:=fun _ => 1) (h.mono fun _ k => k.1)).trans (one _)
    rw [normal,m,mul_one] at e
    have d : N u (fun _ => 1)∈base l t := by rw [one];exact one_mem _
    have f : Single u 8 M q a (fun _ => 1) y b := h.mono fun _ k => k.2
    obtain ⟨v,h₀⟩ := s.single f e d
    refine ⟨h₀,v,by rw [m];exact one_mem _,?_⟩
    rw [SigmaCargo.advance (L:=id) (V:=M) f,SigmaCargo.out]
    exact sub_mem (mul_mem (mul_mem d (add_mem h₀ (one_mem _)))
      (add_mem (add_mem (pow_mem v _) v) (one_mem _))) (one_mem _)
  rcases Ultrafilter.eventually_or.mp h with v|h
  · rw [N_eq (v.mono fun _ e => e.eq),N_mul,SigmaWake.N_pow] at p
    obtain ⟨a₀,q₀,w⟩ := s.powers (SigmaSail.power v) (by decide) p
    exact ⟨a₀,q₀,by rw [N_eq (v.mono fun _ e => e.double)];exact q₀,w⟩
  have k : Triples u 8 M q a r y b := h.mono fun _ e => e.1
  by_cases dep : N u r∈SigmaQuota.line (base l t) (N u q)
  · exact triple s k e dep
  have v : N u a∉base l t := fun h => dep (lower _ _ (s.paired k e h).2)
  exact (SigmaGale.triple s k ⟨v,fun h => v (s.left k.swap ((normal_swap u q a r) ▸ e) h).2,dep⟩ e).elim

theorem forward (s : Seed l t) (v : ∀ᶠ i in u,Possible (M i) (x i) (b i))
    (h : N u x∈base l t) : All u (base l t) x ∧ N u b∈base l t := by
  unfold Possible at v
  choose! a q r y z g using fun i (e : ∃ t q r y z,Row (M i) (x i) (b i) t q r y z) => e
  have e : ∀ᶠ i in u,Row (M i) (x i) (b i) (a i) (q i) (r i) (y i) (z i) :=
    v.mono fun i k => g i k
  obtain ⟨u',v',w,m⟩ := process s e h
  exact ⟨SigmaFrith.all e u' v' w,m⟩

#print axioms positive
#print axioms size
#print axioms no_fresh
#print axioms triple
#print axioms process
#print axioms forward

end
end SigmaBar

