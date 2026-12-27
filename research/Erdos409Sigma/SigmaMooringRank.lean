import SigmaMooringFour

/-! Any two prime coordinates suffice for algebraic recovery in an
extension of a field in which no three steps earn one unit. -/

namespace SigmaMooring
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaCargo (G)
open SigmaReef (Credit Full)
open IntermediateField
variable {u : Ultrafilter ℕ} {M a q r s c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {E F : IntermediateField ℚ (U u)} {w D : ℕ} {ε : ℝ} {X Y : U u}

def Free (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) (X : U u) :=
  ∀ F : IntermediateField ℚ (U u),E≤ F → X∉F.acl → Credit l F X 0

lemma Four.input_bound {m A Q R S C Y B : ℕ} (h : Four w m A Q R S C Y B) :
    A*(Q*R*S)^2≤ m^w := by
  refine le_trans ?_ h.cap
  rw [h.eq,mul_pow,mul_pow,←mul_assoc,←mul_assoc]
  have d := (Nat.le_succ A).trans (Nat.le_mul_of_pos_left _ h.cp)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul d (square_le_G _))
    (square_le_G _)) (square_le_G _)

lemma Rows.free_a (h : Rows u w M a q r s c y b) (l : Tendsto M u atTop)
    (z : input u a q r s∈E.acl) : Free l E (N u a) := by
  let B := fun i => (q i*r i*s i)^2
  have p : Part u B a 1 := by
    refine ⟨one_pos,?_⟩
    filter_upwards [h] with i k
    have v := (Nat.coprime_primes k.pa k.pq).mpr k.aq
    have t := (Nat.coprime_primes k.pa k.pr).mpr k.ar
    have d := (Nat.coprime_primes k.pa k.ps).mpr k.as₀
    exact ⟨k.pa.pos,pow_pos (mul_pos (mul_pos k.pq.pos k.pr.pos) k.ps.pos) _,
      ((v.mul_right t).mul_right d).pow_right _,Nat.coprime_one_right _⟩
  have v : ∀ᶠ i in u,B i*a i^1≤M i^w :=
    Filter.Eventually.mono h fun i k => by rw [pow_one,mul_comm];exact k.input_bound
  intro F e
  apply p.credit (p.small_of l v)
  unfold B
  rw [pow_one,mul_comm,SigmaWake.N_pow,N_mul,N_mul]
  exact acl_mono e z

lemma Rows.free_q (h : Rows u w M a q r s c y b) (l : Tendsto M u atTop)
    (z : input u a q r s∈E.acl) : Free l E (N u q) := by
  let B := fun i => a i*(r i*s i)^2
  have p : Part u B q 2 := by
    apply Part.prime (by decide)
    filter_upwards [h,l.eventually (eventually_ge_atTop 2)] with i k e
    have v := (Nat.coprime_primes k.pq k.pa).mpr k.aq.symm
    have t := (Nat.coprime_primes k.pq k.pr).mpr k.qr
    have d := (Nat.coprime_primes k.pq k.ps).mpr k.qs
    exact ⟨k.pq,e.trans_lt k.lq,mul_pos k.pa.pos (pow_pos (mul_pos k.pr.pos k.ps.pos) _),
      v.mul_right ((t.mul_right d).pow_right _)⟩
  have v : ∀ᶠ i in u,B i*q i^2≤M i^w := by
    filter_upwards [h] with i k
    unfold B
    rw [mul_assoc,←mul_pow,mul_comm (_*_),←mul_assoc (q i)]
    exact k.input_bound
  intro F e
  apply p.credit (p.small_of l v)
  unfold B
  rw [N_mul,SigmaWake.N_pow,N_mul,mul_assoc,←mul_pow,mul_comm (_*_),←mul_assoc (N u q)]
  exact acl_mono e z

lemma Safe.under (b : Safe l ε (D+1) E) (k : E≤ F) (v : X∈F)
    (p : X∉E.acl → Credit l E X 0) :
    ∃ G : IntermediateField ℚ (U u),E≤ G ∧ G≤ F ∧ X∈G.acl ∧ Safe l ε D G := by
  by_cases j : X∈E.acl
  · exact ⟨E,le_rfl,k,j,b.reduce (by omega)⟩
  exact ⟨_,le_adjoinSet E {X},adjoinSet_le_iff.mpr ⟨k,Set.singleton_subset_iff.mpr v⟩,
    SigmaQuota.enters E X,b.step (p j)⟩

/-- Force any finite family of free coordinates into the closure,
remaining inside a specified ambient field. -/
theorem Safe.family {T : Finset (U u)} (b : Safe l ε (D+T.card) E) (k : E≤ F)
    (p : ∀ X∈T,X∈F ∧ Free l E X) :
    ∃ G : IntermediateField ℚ (U u),E≤ G ∧ G≤ F ∧ (∀ X∈T,X∈G.acl) ∧ Safe l ε D G := by
  induction T using Finset.induction_on generalizing D with
  | empty => exact ⟨E,le_rfl,k,by simp,by simpa only [card_empty,add_zero] using b⟩
  | @insert X T e ih =>
    rw [card_insert_of_notMem e,←Nat.add_assoc,Nat.add_right_comm] at b
    obtain ⟨G,o,m,d,q⟩ := ih b (fun Y v => p Y (mem_insert_of_mem v))
    obtain ⟨w,c⟩ := p X (mem_insert_self _ _)
    obtain ⟨H,s,t,z,g⟩ := q.under m w (c G o)
    refine ⟨H,o.trans s,t,?_,g⟩
    intro Y v
    rcases mem_insert.mp v with rfl|v
    · exact z
    exact acl_mono s (d Y v)

lemma Safe.pair (b : Safe l ε 3 E) (k : E≤ F) (x : X∈F.acl) (y : Y∈F.acl)
    (p : Free l E X) (q : Free l E Y) :
    ∃ G : IntermediateField ℚ (U u),E≤ G ∧ G≤ F.acl ∧ X∈G.acl ∧ Y∈G.acl ∧ Safe l ε 1 G := by
  let T : Finset (U u) := {X,Y}
  have t : T.card≤2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨G,s,w,v,g⟩ := (b.reduce (by omega : 1+T.card≤3)).family (k.trans (le_acl _)) (by
    intro Z h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨x,p⟩
    rw [mem_singleton.mp h]
    exact ⟨y,q⟩)
  exact ⟨G,s,w,v X (by simp [T]),v Y (by simp [T]),g⟩

lemma Recovered.mono (m : Recovered E a q r s y b) (g : E≤ F.acl) : Recovered F a q r s y b := by
  have t : E.acl≤ F.acl := by simpa only [acl_acl] using acl_mono g
  exact ⟨t m.1,t m.2.1,t m.2.2.1,t m.2.2.2.1,t m.2.2.2.2⟩

/-- Once the initial field has no gain in three steps, every pair
of prime coordinates spans the entire transition over it. -/
theorem Rows.rank (h : Rows u w M a q r s c y b) (d : Safe l ε 3 E) (e : ε≤1)
    (v : N u c∈E.acl) (z : input u a q r s∈E.acl)
    (k : E≤ F) (p : Two F a q r s) : Recovered F a q r s y b := by
  have fa := h.free_a l z
  have fq := h.free_q l z
  have fr := h.swap.free_q (E:=E) l (by rwa [input_swap])
  have fs := h.back.swap.free_q (E:=E) l (by rwa [input_swap,input_back])
  have solve {X Y : U u} (x : X∈F.acl) (y₀ : Y∈F.acl)
      (fx : Free l E X) (fy : Free l E Y)
      (g : ∀ G : IntermediateField ℚ (U u),X∈G.acl → Y∈G.acl → Two G a q r s) :
      Recovered F a q r s y b := by
    obtain ⟨G,i,j,a₀,b₀,w₀⟩ := d.pair k x y₀ fx fy
    exact (h.closed (w₀.no_full e le_rfl) (acl_mono i v) (acl_mono i z) (g G a₀ b₀)).mono j
  rcases p with ⟨i,j|j|j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact solve i j fa fq fun _ m n => .inl ⟨m,.inl n⟩
  · exact solve i j fa fr fun _ m n => .inl ⟨m,.inr (.inl n)⟩
  · exact solve i j fa fs fun _ m n => .inl ⟨m,.inr (.inr n)⟩
  · exact solve i j fq fr fun _ m n => .inr (.inl ⟨m,n⟩)
  · exact solve i j fq fs fun _ m n => .inr (.inr (.inl ⟨m,n⟩))
  exact solve i j fr fs fun _ m n => .inr (.inr (.inr ⟨m,n⟩))

theorem Rows.rank_one (h : Rows u w M a q r s (fun _ => 1) y b) (d : Safe l ε 3 E)
    (e : ε≤1) (z : input u a q r s∈E.acl) (k : E≤ F) (p : Two F a q r s) :
    Recovered F a q r s y b := h.rank d e (by rw [SigmaCargo.one];exact one_mem _) z k p

#print axioms Four.input_bound
#print axioms Rows.free_a
#print axioms Rows.free_q
#print axioms Safe.under
#print axioms Safe.family
#print axioms Safe.pair
#print axioms Recovered.mono
#print axioms Rows.rank
#print axioms Rows.rank_one

end
end SigmaMooring
