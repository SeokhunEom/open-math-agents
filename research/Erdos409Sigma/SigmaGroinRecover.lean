import SigmaGroinRow

/-! A lost transition over a field admitting no gain in three steps
cannot come from a single prime to powers two, four or six. The ordinary
three-prime case supplies a fresh split, irrespective of the upper cap. -/

namespace SigmaGroin
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaHarbour (Sample Bundle)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaSail (All)
open SigmaQuint (Offset)
open SigmaTri (Choice first index cl)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad plain)
open SigmaDahlia (Capture transport)
open SigmaMooring (Safe Free Two Recovered Part)
open SigmaReef (Single Triples Full)
open SigmaWake (N_pow)
open SigmaQuota (line enters)
open SigmaFerry (Fresh)
open IntermediateField hiding normal
variable {u v : Ultrafilter ℕ} {V H K p x m M a q r s y b X Y : ℕ → ℕ}
variable {l : Tendsto M u atTop} {ε : ℝ} {d k : ℕ}
variable {E F : IntermediateField ℚ (U u)}

def Lost (u : Ultrafilter ℕ) (E : IntermediateField ℚ (U u)) (X Y : ℕ → ℕ) :=
  N u X∈E.acl ∧ ¬(All u E.acl X ∧ N u Y∈E.acl)

lemma powers {n : ℕ} (h : N u a∈E) (j : N u q∈E)
    (v : ∀ᶠ i in u,(a i).Prime ∧ (q i).Prime ∧ X i=a i*q i^n) : All u E X := by
  have da := All.single h (v.mono fun _ t => .inr t.1)
  have dq := All.single j (v.mono fun _ t => .inr t.2.1)
  intro z d
  exact da.mul (SigmaOutcrop.all_pow (k:=n) dq) z ((d.and v).mono fun _ t => by
    simpa only [t.2.2.2] using t.1)

lemma plain_closed (h : ¬Full l E)
    (g : ∀ᶠ i in u,Plain (M i) (X i) (Y i) (a i) (q i) (y i) (b i))
    (z : Lost u E X Y) : False := by
  have k : Single u 10 M q a (fun _ => 1) y b := g.mono fun _ e => e.1
  have j : N u (fun _ => 1)∈E.acl := by rw [SigmaCargo.one];exact one_mem _
  have w := z.1
  rw [N_eq (g.mono fun _ t => t.2.1),N_mul,N_pow] at w
  have q₀ : N u q∈E.acl := by
    by_contra t
    exact h (SigmaReef.single l k w j t)
  have p := E.acl.div_mem w (pow_mem q₀ 2)
  have n : N u q≠0 := SigmaPlace.prime_nz (g.mono fun _ e => e.1.px)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ n)] at p
  refine z.2 ⟨powers (n:=2) p q₀ (g.mono fun _ t => ⟨t.1.pa,t.1.px,t.2.1⟩),?_⟩
  rw [N_eq (g.mono fun _ e => e.2.2),SigmaRank.eval_state,
    SigmaCargo.advance (L:=id) (V:=M) k,SigmaCargo.out]
  exact sub_mem (mul_mem (mul_mem j (add_mem p (one_mem _)))
    (add_mem (add_mem (pow_mem q₀ _) q₀) (one_mem _))) (one_mem _)

lemma quartic (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,Quartic (M i) (X i) (Y i) (a i) (q i) (y i) (b i)) :
    SigmaWake.Transition u M 10 4 SigmaWake.quartic q a y b := by
  refine ⟨by decide,SigmaWake.four,g.mono fun _ h => ⟨h.pq.pos,h.pa.pos,h.cp⟩,?_,?_,
    g.mono fun _ h => h.py,g.mono fun _ h => h.high.le,g.mono fun _ h => h.pos,
    SigmaWake.lift_four (g.mono fun _ h => h.step)⟩
  · filter_upwards [l.eventually (eventually_ge_atTop 4),g] with i m t
    exact t.pq.coprime_iff_not_dvd.mpr fun h =>
      (m.trans_lt t.large).not_ge (Nat.le_of_dvd (by decide) h)
  filter_upwards [g] with i h
  exact ⟨h.large.le.trans ((Nat.le_self_pow (by decide : 4≠0) _).trans
    (Nat.le_mul_of_pos_left _ h.pa.pos)),h.cap⟩

lemma fourth_closed (h : ¬Full l E)
    (g : ∀ᶠ i in u,Quartic (M i) (X i) (Y i) (a i) (q i) (y i) (b i))
    (z : Lost u E X Y) : False := by
  have j := quartic l g
  have w := z.1
  rw [N_eq (g.mono fun _ t => t.input),N_mul,N_pow] at w
  have d : N u q∈E.acl := by
    by_contra t
    exact h (j.full l w t)
  have p := E.acl.div_mem w (pow_mem d 4)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ j.qnz)] at p
  refine z.2 ⟨powers (n:=4) p d (g.mono fun _ t => ⟨t.pa,t.pq,t.input⟩),?_⟩
  rw [N_eq (g.mono fun _ t => t.output),N_mul,N_pow]
  exact j.out p d

lemma triple (h : Safe l ε 3 E) (e : ε≤1)
    (g : ∀ᶠ i in u,Triple (M i) (X i) (Y i) (a i) (q i) (r i) (y i) (b i))
    (z : Lost u E X Y) : Fresh E a q r := by
  have p : Triples u 10 M q a r y b := g.mono fun _ t => t.pair
  have w := z.1
  rw [N_eq (g.mono fun _ t => t.input),N_mul,N_pow,N_mul] at w
  have v := h.end_of e (by decide)
  apply (SigmaReef.dichotomy l p w (v.full e) (v.extra e)).resolve_left
  rintro ⟨i,d,c⟩
  have a₀ := All.single i (g.mono fun _ t => .inr t.pair.pa)
  have q₀ := All.single d (g.mono fun _ t => .inr t.pair.px)
  have r₀ := All.single c (g.mono fun _ t => .inr t.pair.pq)
  refine z.2 ⟨?_,?_⟩
  · intro t h
    exact a₀.mul (SigmaOutcrop.all_pow (k:=2) (q₀.mul r₀)) t ((h.and g).mono fun _ k => by
      simpa only [k.2.input] using k.1)
  rw [N_eq (g.mono fun _ t => t.output),SigmaRank.eval_state,
    ←(SigmaLagoon.step p).eq,SigmaContact.output,SigmaContact.G,SigmaContact.G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

#print axioms Lost
#print axioms powers
#print axioms plain_closed
#print axioms quartic
#print axioms fourth_closed
#print axioms triple

end
end SigmaGroin

