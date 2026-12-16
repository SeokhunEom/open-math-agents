import SigmaFrameSampleAll

/-! A marked position has six available transitions and six prime pairs in the box. -/

namespace SigmaCubicDensity
noncomputable section
open Filter Finset
open scoped Classical
open SigmaFrameSample (Row Visit)
open SigmaDense (level pull support unique_chain)
open SigmaTripleDensity (Mark Limit uniform)
open SigmaSieve (Chain)

variable {u : Ultrafilter ℕ} {C k m n i j : ℕ} {a q : ℕ → ℕ}
variable {L : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

def mark (C : ℕ) : Mark := fun m n a q i =>
  i+5< n ∧ ∀ j≤5,q (i+j)≤ C*m ∧ a (i+j)≤ C*m

lemma visit (e : Chain m n a q) (t : mark C m n a q i) (h : j≤3) :
    Visit C m (q (i+j)) (a (i+j)) (q (i+j+1)) (a (i+j+1))
      (q (i+j+2)) (a (i+j+2)) (q (i+j+3)) (a (i+j+3)) := by
  obtain ⟨y,z⟩ := t
  obtain ⟨hq,ha⟩ := z j (by omega)
  obtain ⟨hr,hb⟩ := z (j+1) (by omega)
  obtain ⟨hz,hc⟩ := z (j+2) (by omega)
  rw [←Nat.add_assoc] at hr hb hz hc
  obtain ⟨_,_,ne,_,w,_⟩ := e.1 (i+j+2) (by omega)
  refine ⟨⟨⟨e.edge (by omega : i+j< n),e.edge (by omega : i+j+1< n),w,hq,ha,hr⟩,
    e.edge (by omega : i+j+2< n),ne.symm,hz⟩,?_,(e.1 (i+j+1) (by omega)).2.2.1.symm,hc⟩
  exact SigmaTripleDensity.window e (i:=i+j) ⟨by omega,hq,ha,hr,hb⟩

abbrev coord (Q : ℕ → ℕ → ℕ) (j : ℕ) := pull (fun m i => Q m (i+j))

#print axioms visit
end
end SigmaCubicDensity

/-! All four offsets in the same ultrafilter give rich rows. Distinct positions produce different pairs by strict growth. -/

namespace SigmaCubicDensity
noncomputable section
open Filter Finset
open scoped Classical
open SigmaFrameSample (Row Visit)
open SigmaDense (level pull support unique_chain)
open SigmaTripleDensity (Mark Limit uniform)
open SigmaSieve (Chain)

variable {u : Ultrafilter ℕ} {C k m n i j : ℕ} {a q : ℕ → ℕ}
variable {L : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

lemma sample (d : SigmaDense.Full u level) (s : support T∈u) (p : 0< C)
    (h : ∀ m, (T m).Nonempty → Chain m (L m) (A m) (Q m))
    (b : ∀ m,∀ i∈T m, mark C m (L m) (A m) (Q m) i) (z : j≤3) :
    Row u (fun _ => C) level (coord Q j) (coord A j) (coord Q (j+1)) (coord A (j+1))
      (coord Q (j+2)) (coord A (j+2)) (coord Q (j+3)) (coord A (j+3)) := by
  have f : ∀ᶠ i in u,i∈support T := s
  have e := (unique_chain h j (fun m i hi => by have := (b m i hi).1;omega)).at s
  constructor
  · filter_upwards [f] with i hi
    let m := i.unpair.1
    let x := i.unpair.2
    have t := visit (h m ⟨x,hi⟩) (b m x hi) z
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc] at t
    exact t
  apply d.both p _ e
  filter_upwards [f] with i hi
  have y := visit (h _ ⟨_,hi⟩) (b _ _ hi) z
  exact ⟨y.t.e.src.qp,y.t.hq,y.t.e.src.ap,y.t.ha⟩

lemma sparse (p : 0< C) (k : ℕ) : ∀ᶠ m in atTop,Limit (mark C) k m := by
  apply SigmaTripleDensity.uniform k
  intro L A Q T h z
  by_contra y
  have g : ∃ᶠ m in atTop,m≤ k*(T m).card := by
    simpa only [Filter.Frequently,not_le] using y
  obtain ⟨u,s,l,d⟩ := SigmaDense.at_positions g
  exact SigmaFrameSample.impossible l (SigmaEnvelope.constant p)
    (sample d s p h z (j:=0) (by decide)) (sample d s p h z (j:=1) (by decide))
    (sample d s p h z (j:=2) (by decide)) (sample d s p h z (j:=3) (by decide))

#print axioms sample
#print axioms sparse
end
end SigmaCubicDensity

/-! For any fixed C six consecutive pairs in the box have sublinear frequency. A cubic height bound implies a box bound. -/

namespace SigmaCubicDensity
noncomputable section
open Filter Finset
open scoped Classical
open SigmaFrameSample (Row Visit)
open SigmaDense (level pull support unique_chain)
open SigmaTripleDensity (Mark Limit uniform)
open SigmaSieve (Chain)

variable {u : Ultrafilter ℕ} {C k m n i j : ℕ} {a q : ℕ → ℕ}
variable {L : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

theorem count (p : 0< C) (k : ℕ) :
    ∃ M,∀ m≥ M,∀ (L : ℕ) (a q : ℕ → ℕ) (T : Finset ℕ), Chain m L a q →
      (∀ i∈T,i+5< L ∧ ∀ j≤5,q (i+j)≤ C*m ∧ a (i+j)≤ C*m) → k*T.card< m :=
  eventually_atTop.1 (sparse p k)

lemma box (p : 0< m) (e : Chain m n a q) (h : i≤ n) (b : a i*q i^2≤ C*m^3) :
    q i≤ C*m ∧ a i≤ C*m := by
  obtain ⟨_,_,_,_,_,ha,hq,_⟩ := e.1 i h
  have t : 0< m^2 := pow_pos p _
  constructor
  · apply le_of_mul_le_mul_right _ t
    calc
      q i*m^2 ≤ q i*(a i*q i) := by rw [sq];gcongr
      _ = a i*q i^2 := by ring
      _ ≤ C*m^3 := b
      _ = C*m*m^2 := by ring
  apply le_of_mul_le_mul_right _ t
  calc
    a i*m^2 ≤ a i*q i^2 := by gcongr
    _ ≤ C*m^3 := b
    _ = C*m*m^2 := by ring

#print axioms count
#print axioms box
end
end SigmaCubicDensity

/-! The sublinear bound holds for the entire initial segment below any fixed multiple of the cubic scale. -/

namespace SigmaCubicDensity
noncomputable section
open Filter Finset
open scoped Classical
open SigmaFrameSample (Row Visit)
open SigmaDense (level pull support unique_chain)
open SigmaTripleDensity (Mark Limit uniform)
open SigmaSieve (Chain)

variable {u : Ultrafilter ℕ} {C k m n i j : ℕ} {a q : ℕ → ℕ}
variable {L : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

theorem cubic (p : 0< C) (k : ℕ) :
    ∃ M,∀ m≥ M,∀ (L : ℕ) (a q : ℕ → ℕ) (i : ℕ),Chain m L a q →
      i≤ L → a i*q i^2≤ C*m^3 → k*(i+1)< m := by
  obtain ⟨M,h⟩ := count p (2*k)
  refine ⟨M+12*k+1,?_⟩
  intro m hm L a q i e f g
  have j := h m (by omega) L a q (range (i-5)) e (by
    intro x hx
    have w := mem_range.mp hx
    refine ⟨by omega,?_⟩
    intro y hy
    have l := SigmaDense.grows e (by omega : x+y< i) f
    exact box (by omega) e (by omega) (l.le.trans g))
  rw [card_range,mul_assoc] at j
  have y := Nat.mul_le_mul_left k (show i+1≤ i-5+6 by omega)
  rw [Nat.mul_add k (i-5) 6,mul_comm k 6] at y
  omega

theorem total (p : 0< C) (k : ℕ) :
    ∃ M,∀ m≥ M,∀ (L : ℕ) (a q : ℕ → ℕ) (S : Finset ℕ),Chain m L a q →
      (∀ i∈S,i≤ L ∧ a i*q i^2≤ C*m^3) → k*S.card< m := by
  obtain ⟨M,h⟩ := cubic p k
  refine ⟨M+1,?_⟩
  intro m hm L a q S e g
  rcases S.eq_empty_or_nonempty with rfl|n
  · simp only [card_empty,mul_zero]
    omega
  let i := S.max' n
  have hi := g _ (max'_mem S n)
  have t : S ⊆ range (i+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' S j hj))
  have u := card_le_card t
  rw [card_range] at u
  exact lt_of_le_of_lt (Nat.mul_le_mul_left k u) (h _ (by omega) _ _ _ _ e hi.1 hi.2)

#print axioms cubic
#print axioms total
end
end SigmaCubicDensity
