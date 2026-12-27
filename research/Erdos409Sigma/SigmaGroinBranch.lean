import SigmaGroinRecover

/-! The mixed row has rank one over the initial field. Four distinct
primes have rank at most two, and every pair generates their closure. -/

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

structure MixedFresh (E : IntermediateField ℚ (U u)) (a q r Y : ℕ → ℕ) : Prop where
  input : N u a*N u q^4*N u r^2∈E.acl
  fq : N u q∉E.acl
  fa : N u a∉E.acl
  fr : N u r∉E.acl
  partner : N u r∈line E (N u q)
  base : N u a∈line E (N u q)
  next : N u Y∈line E (N u q)

lemma mixed (h : Safe l ε 3 E) (e : ε≤1)
    (g : ∀ᶠ i in u,Hybrid (M i) (X i) (Y i) (a i) (q i) (r i) (y i) (b i))
    (z : Lost u E X Y) : MixedFresh E a q r Y := by
  have p := g.mono fun _ t => t.1
  have j : ¬(N u a∈E.acl ∨ N u q∈E.acl ∨ N u r∈E.acl) := by
    intro d
    obtain ⟨_,_,_,k,c⟩ := SigmaBasalt.mixed l p (h.no_full e (by decide)) z.1 d
    exact z.2 ⟨c,k⟩
  push Not at j
  let A := fun i => a i*r i^2
  have m : Part u A q 4 := by
    apply Part.prime (by decide)
    filter_upwards [p,l.eventually (eventually_ge_atTop 4)] with i v d
    have qa := (Nat.coprime_primes v.pq v.pa).mpr v.aq.symm
    have qr := (Nat.coprime_primes v.pq v.pr).mpr v.qr
    exact ⟨v.pq,d.trans_lt v.lq,mul_pos v.pa.pos (pow_pos v.pr.pos _),
      qa.mul_right (qr.pow_right _)⟩
  have v : ∀ᶠ i in u,A i*q i^4≤ M i^9 := by
    filter_upwards [p] with i t
    unfold A
    rw [mul_right_comm,←t.input]
    exact t.cap
  have u₁ := z.1
  rw [N_eq (p.mono fun _ t => t.input),N_mul,N_mul,N_pow,N_pow] at u₁
  have k : N u A*N u q^4∈E.acl := by
    unfold A
    rw [N_mul,N_pow,mul_right_comm]
    exact u₁
  have c := h.step (m.credit (m.small_of l v) k j.2.1)
  obtain ⟨a₀,_,r₀,w,_⟩ := SigmaBasalt.mixed l p (c.no_full e (by decide))
    (acl_mono (le_adjoinSet E {N u q}) z.1) (.inr (.inl (enters E _)))
  exact ⟨u₁,j.2.1,j.1,j.2.2,r₀,a₀,w⟩

lemma MixedFresh.left (h : MixedFresh E a q r Y) : line E (N u a)=line E (N u q) :=
  SigmaQuota.exchange h.base h.fa

lemma MixedFresh.right (h : MixedFresh E a q r Y) : line E (N u r)=line E (N u q) :=
  SigmaQuota.exchange h.partner h.fr

structure FourFresh (E : IntermediateField ℚ (U u)) (a q r s y b : ℕ → ℕ) : Prop where
  input : SigmaMooring.input u a q r s∈E.acl
  few : ¬Two E a q r s
  span : ∀ F : IntermediateField ℚ (U u),E≤ F → Two F a q r s → Recovered F a q r s y b

lemma four (h : Safe l ε 3 E) (e : ε≤1)
    (g : ∀ᶠ i in u,Tetra (M i) (X i) (Y i) (a i) (q i) (r i) (s i) (y i) (b i))
    (z : Lost u E X Y) : FourFresh E a q r s y b := by
  have p : SigmaMooring.Rows u 10 M a q r s (fun _ => 1) y b := g.mono fun _ t => t.four
  have w := z.1
  rw [N_eq (g.mono fun _ t => t.shape.eq),N_mul,N_pow,N_mul,N_mul] at w
  refine ⟨w,?_,fun _ t r => p.rank_one h e w t r⟩
  intro t
  obtain ⟨i,d,c,k,m⟩ := p.closed_one (h.no_full e (by decide)) w t
  have a₀ := All.single i (g.mono fun _ t => .inr t.shape.pa)
  have q₀ := All.single d (g.mono fun _ t => .inr t.shape.pq)
  have r₀ := All.single c (g.mono fun _ t => .inr t.shape.pr)
  have s₀ := All.single k (g.mono fun _ t => .inr t.shape.ps)
  refine z.2 ⟨?_,?_⟩
  · intro t h
    exact a₀.mul (SigmaOutcrop.all_pow (k:=2) ((q₀.mul r₀).mul s₀)) t ((h.and g).mono fun _ k => by
      simpa only [k.2.shape.eq] using k.1)
  rw [N_eq (g.mono fun _ t => t.output),N_mul,N_pow]
  exact m

def Branch (u : Ultrafilter ℕ) (E : IntermediateField ℚ (U u))
    (M X Y a q r s y b : ℕ → ℕ) :=
  ((∀ᶠ i in u,Triple (M i) (X i) (Y i) (a i) (q i) (r i) (y i) (b i)) ∧ Fresh E a q r) ∨
  ((∀ᶠ i in u,Hybrid (M i) (X i) (Y i) (a i) (q i) (r i) (y i) (b i)) ∧ MixedFresh E a q r Y) ∨
  ((∀ᶠ i in u,Tetra (M i) (X i) (Y i) (a i) (q i) (r i) (s i) (y i) (b i)) ∧
    FourFresh E a q r s y b)

theorem propagate (h : Safe l ε 3 E) (e : ε≤1)
    (g : ∀ᶠ i in u,Row (M i) (X i) (Y i) (a i) (q i) (r i) (s i) (y i) (b i))
    (z : Lost u E X Y) : Branch u E M X Y a q r s y b := by
  have w := h.no_full e (by decide)
  unfold Row at g
  rcases Ultrafilter.eventually_or.mp g with p|p
  · exact (plain_closed w p z).elim
  rcases Ultrafilter.eventually_or.mp p with p|p
  · exact (fourth_closed w p z).elim
  rcases Ultrafilter.eventually_or.mp p with p|p
  · exact .inl ⟨p,triple h e p z⟩
  rcases Ultrafilter.eventually_or.mp p with p|p
  · obtain ⟨_,_,v,t⟩ := SigmaOutcrop.forward l p w z.1
    exact (z.2 ⟨t,v⟩).elim
  rcases Ultrafilter.eventually_or.mp p with p|p
  · exact .inr (.inl ⟨p,mixed h e p z⟩)
  exact .inr (.inr ⟨p,four h e p z⟩)

theorem expose (h : Safe l ε 3 E) (e : ε≤1) (g : ∀ᶠ i in u,Possible (M i) (X i) (Y i))
    (z : Lost u E X Y) : ∃ a q r s y b,Branch u E M X Y a q r s y b := by
  choose! a q r s y b t using fun i (w : Possible (M i) (X i) (Y i)) =>
    (show ∃ a q r s y b,Row (M i) (X i) (Y i) a q r s y b from w)
  exact ⟨a,q,r,s,y,b,propagate h e (g.mono fun i w => t i w) z⟩

#print axioms MixedFresh
#print axioms mixed
#print axioms MixedFresh.left
#print axioms MixedFresh.right
#print axioms FourFresh
#print axioms four
#print axioms Branch
#print axioms propagate
#print axioms expose

end
end SigmaGroin

