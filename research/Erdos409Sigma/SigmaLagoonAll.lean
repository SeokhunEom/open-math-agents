import SigmaEstuaryAll
import SigmaWakeSpace
import SigmaFerryPositive

/-! A single field recovers every marked triple of fixed width, including unbalanced triples. -/

/- Prime triples of arbitrary fixed exponent admit a common height envelope. -/

namespace SigmaLagoon
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Row Wins slope exchange moves)
open SigmaSequence (Fuel desk stage)
variable {C p : ℝ} {S : Set (U u)}
open SigmaEstuary (Packet Reply Sized)
open SigmaEcho (Motion Control Low)
open SigmaHarbor (Cheap Done)
open SigmaFerry (Step Fresh)
variable {width : ℕ}

def Universal (width : ℕ) (u : Ultrafilter ℕ) (M : ℕ → ℕ) (C : ℝ) :=
  (width:ℝ)+1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (a q r y : ℕ → ℕ)
    (H : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) (s : U u),
    Packet width u M a q r y → Motion H D s a q r y → Control M ε H D → Low u M ε s →
    Reply width M C ε H D s

lemma universal (width : ℕ) (l : Tendsto M u atTop) : ∃ C,Universal width u M C := by
  obtain ⟨C,_,h⟩ := SigmaEstuary.uniform width l
  refine ⟨max ((width:ℝ)+1) C,le_max_left ..,?_⟩
  intro ε p a q r y H D s g m d l₀
  exact (h ε p a q r y H D s g m d l₀).mono p.le (le_max_right ..)

lemma sized (p : ∀ᶠ i in u,(a i).Prime) (b : ∀ᶠ i in u,a i ≤ M i^width) :
    Sized width u M a := by
  filter_upwards [p,b] with i h e
  have z : 0<(a i:ℝ) := by exact_mod_cast h.pos
  have t : (a i:ℝ)≤(M i:ℝ)^width := by exact_mod_cast e
  have d := Real.log_le_log z t
  rw [Real.log_pow] at d
  exact d.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.log_natCast_nonneg _))

lemma packet (g : Step u M a q r y b) (lo : ∀ᶠ i in u,M i≤ a i)
    (t : ∀ᶠ i in u,a i≤ M i^width ∧ q i≤ M i^width ∧ r i≤ M i^width) :
    Packet width u M a q r y :=
  ⟨g.py,g.pq,g.pr,g.dis.mono fun _ z => z.2.2,lo,g.high,
    sized g.pa (t.mono fun _ z => z.1),sized g.pq (t.mono fun _ z => z.2.1),
    sized g.pr (t.mono fun _ z => z.2.2)⟩

#print axioms universal
#print axioms sized
#print axioms packet

end
end SigmaLagoon

/- A rational slope with zero derivative is impossible in a row with no gain. -/

namespace SigmaLagoon
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Row Wins slope exchange moves)
open SigmaSequence (Fuel desk stage)
variable {C p : ℝ} {S : Set (U u)}
open SigmaEstuary (Packet Reply Sized)
open SigmaEcho (Motion Control Low)
open SigmaHarbor (Cheap Done)
open SigmaFerry (Step Fresh)
variable {width : ℕ}

lemma option (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (g : Step u M a q r y b) (k : Fresh E a q r) (l : Tendsto M u atTop)
    (j : Universal width u M C) (t : Packet width u M a q r y)
    (o : 0<ε) (e : ε<1) :
    Earns M (line E (N u q)) D ε ∨ Cheap l C E (N u q) ε := by
  by_cases v : Wins M (line E (N u q)) D ε
  · exact .inl v.earns
  right
  have i : ∀ z∈line E (N u q),D z∈line E (N u q) :=
    fun _ v => SigmaQuota.stable f h.norm v
  have m : Motion (line E (N u q)).toSubfield D (slope D r) a q r y :=
    ⟨h.ma,h.mq,h.mr,(line E (N u q)).div_mem (i _ h.mr) h.mr,
      (SigmaFerry.direction h f k.fr k.fa).2,h.motion,h.norm,h.derive,
      SigmaEcho.zero_at g.py g.eq,h.vanish l e g.py g.high g.bn g.eq v,
      i,h.localize l e g.py g.high v⟩
  obtain ⟨i,n,_,_,w,x,mx,nx,b₀,y₀⟩ :=
    j.2 ε o _ _ _ _ _ _ _ t m (h.control v o.le) (h.slope_low v)
  have d : D x≠0 := by
    intro z
    rw [z] at b₀
    obtain ⟨_,z₀⟩ := SigmaQuota.rational_of_zero w ((mul_eq_zero.mp b₀.symm).resolve_right nx)
    exact v (g.stationary l k h f (by rw [z₀];apply f;exact E.algebraMap_mem (-(i:ℚ)/n)) e)
  refine ⟨x,mx,?_,y₀⟩
  rw [exchange (E:=E) (x:=N u q) mx (moves f d)]
  exact enters _ _

lemma ceiling (j : Universal width u M C) (t : Packet width u M a q r y)
    (e : 1≤ε) : Cheap l C E (N u q) ε := by
  refine ⟨N u q,enters _ _,enters _ _,?_⟩
  have h := j.1.trans (le_mul_of_one_le_right ((by positivity : 0≤(width:ℝ)+1).trans j.1) e)
  filter_upwards [t.pq,t.bq,eventually_rep_mk u (fun i => (q i:ℚ))] with i p k z
  rw [show (N u q).rep i=(q i:ℚ) from z,log_nat p.ne_zero,←mul_assoc]
  exact k.trans (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _))

#print axioms option
#print axioms ceiling

end
end SigmaLagoon

/- At a terminal field a small gain doubles at every step, contradicting the height of the prime. -/

namespace SigmaLagoon
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Row Wins slope exchange moves)
open SigmaSequence (Fuel desk stage)
variable {C p : ℝ} {S : Set (U u)}
open SigmaEstuary (Packet Reply Sized)
open SigmaEcho (Motion Control Low)
open SigmaHarbor (Cheap Done)
open SigmaFerry (Step Fresh)
variable {width : ℕ}

lemma no_fresh (h : Done l (2*C) E) (j : Universal width u M C)
    (t : (Base l : Set (U u))⊆E) (g : Step u M a q r y b)
    (c : Packet width u M a q r y) (z : Fresh E a q r) : False := by
  obtain ⟨D,d,n⟩ := z.normalize
  have e := g.row z d n
  obtain ⟨ε,p,a₀⟩ := g.positive l z e d t
  have more : ∀ v : ℝ,0< v → Earns M (line E (N u q)) D v →
      ¬Cheap l C E (N u q) (2*v) := by
    rintro v pv f ⟨x,mx,kx,r⟩
    apply h.quiet ⟨g.short l,e.qnz,pv.le,D,d,n,f⟩ pv
    refine ⟨x,mx,kx,?_⟩
    filter_upwards [r] with i s
    convert s using 1
    ring
  have all : ∀ i : ℕ,Earns M (line E (N u q)) D (2^i*ε) := by
    intro i
    induction i with
    | zero => simpa using a₀.earns
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      have o := more _ (by positivity) ih
      have r : 2*(2^i*ε)<1 := lt_of_not_ge fun m => o (ceiling j c m)
      exact (option e d g z l j c (by positivity) r).resolve_right o
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1/ε) (show (1:ℝ)<2 by norm_num)
  have m : 1 ≤ 2*(2^i*ε) := ((div_lt_iff₀ p).mp hi).le.trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact more _ (by positivity) (all i) (ceiling j c m)

#print axioms no_fresh

end
end SigmaLagoon

/- The size, vanishing and distinctness hypotheses follow from the arithmetic relation. -/

namespace SigmaLagoon
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Row Wins slope exchange moves)
open SigmaSequence (Fuel desk stage)
variable {C p : ℝ} {S : Set (U u)}
open SigmaEstuary (Packet Reply Sized)
open SigmaEcho (Motion Control Low)
open SigmaHarbor (Cheap Done)
open SigmaFerry (Step Fresh)
variable {width : ℕ}

lemma cap (g : Triples u w M q a r y b) :
    ∀ᶠ i in u,a i≤ M i^w ∧ q i≤ M i^w ∧ r i≤ M i^w := by
  filter_upwards [g] with i e
  have t := pow_pos (mul_pos e.px.pos e.pq.pos) 2
  exact ⟨(Nat.le_mul_of_pos_right _ t).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans e.cap),e.swap.aux.2,e.aux.2⟩

lemma step (g : Triples u w M q a r y b) : Step u M a q r y b := by
  refine ⟨g.mono fun _ s => s.pa,g.mono fun _ s => s.px,g.mono fun _ s => s.pq,
    g.mono fun _ s => s.py,g.mono fun _ s => ⟨s.xa.symm,s.qa.symm,s.qx.symm⟩,
    g.mono fun _ s => s.high.le,g.mono fun _ s => s.bp,⟨w,cap g⟩,?_⟩
  unfold output G N
  rw [sub_eq_iff_eq_add]
  simp only [←map_one (liftQ u),←map_mul,←map_add,←map_pow]
  apply mk_eq_mk.mpr
  filter_upwards [g] with i k
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.one_apply]
  exact_mod_cast k.eq.symm

theorem three (h : Done l (2*C) E) (j : Universal width u M C)
    (t : (Base l : Set (U u))⊆E) (g : Triples u width M q a r y b)
    (lo : ∀ᶠ i in u,M i≤ a i) (e : normal u q a r∈E.acl) :
    N u a∈E.acl ∧ N u q∈E.acl ∧ N u r∈E.acl ∧ N u b*N u y^2∈E.acl := by
  obtain ⟨p,d,v⟩ := (SigmaReef.dichotomy l g e h.full h.extra).resolve_right
    (no_fresh h j t (step g) (packet (step g) lo (cap g)))
  refine ⟨p,d,v,?_⟩
  rw [←(step g).eq,output,G,G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

#print axioms cap
#print axioms step
#print axioms three

end
end SigmaLagoon

/- All triples of a fixed width and all pure powers can be handled in the same field. -/

namespace SigmaLagoon
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}
open SigmaHarbor (Closed Restorable Compact Done)
variable {P : Polynomial ℚ}


open SigmaWake (Strong)
variable {width : ℕ}

structure Broad (width : ℕ) (l : Tendsto M u atTop) (E : IntermediateField ℚ (U u)) : Prop
    extends Strong l E where
  spread : ∀ {a q r y b},Triples u width M q a r y b →
    (∀ᶠ i in u,M i≤ a i) → normal u q a r∈E →
    N u a∈E ∧ N u q∈E ∧ N u r∈E ∧ N u b*N u y^2∈E

lemma common (width : ℕ) (l : Tendsto M u atTop) :
    ∃ C : ℝ,2≤ C ∧ Uniform u M C ∧ Universal width u M C := by
  obtain ⟨C,k,v,h⟩ := SigmaQuota.ample l
  obtain ⟨A,e,u₀⟩ := universal width l
  refine ⟨max C A,k.trans (le_max_left ..),⟨v.trans (le_max_left ..),?_⟩,
    e.trans (le_max_right ..),?_⟩
  · intro ε p a q r y F D s g m k x
    exact (h ε p a q r y F D s g m k x).mono p.le (le_max_left ..)
  intro ε p a q r y F D s g m k x
  exact (u₀ ε p a q r y F D s g m k x).mono p.le (le_max_right ..)

lemma broad (h : Done l (2*C) E) (k : 2≤ C) (j : Uniform u M C)
    (e : Universal width u M C) (t : (Base l : Set (U u))⊆E) : Broad width l E.acl :=
  ⟨SigmaWake.strong h k j t,fun g s => three h e t g s⟩

theorem space (l : Tendsto M u atTop) (g : Fuel l S B) (t : (Base l : Set (U u))⊆S) :
    ∃ T : Set (U u),T.Countable ∧
      (∀ a∈cl (S ∪ T),a∈small (rate_top l)) ∧
      Broad width l (cl (S ∪ T)) ∧ Compact l S (cl (S ∪ T)) := by
  obtain ⟨C,k,j,e⟩ := common width l
  obtain ⟨I,_,_,f,p,a,d⟩ := SigmaHarbor.stop g (2*C)
  have : Countable I := a.countable g
  refine ⟨Set.range f,Set.countable_range _,?_,broad d k j e ?_,a.compact (by linarith) g⟩
  · intro b m
    refine SigmaHarbor.bounded (l:=l) ?_ m
    rintro x (b|⟨i,rfl⟩)
    · exact g.1 x b
    exact (a i).paid.1
  exact fun _ x => subset_adjoin ℚ _ (.inl (t x))

theorem seed (width : ℕ) (l : Tendsto M u atTop) {X : ℕ → ℕ} (b : ∀ᶠ j in u,0< X j ∧ X j≤ M j^n) :
    ∃ E : IntermediateField ℚ (U u),N u X∈E ∧ (Base l : Set (U u))⊆E ∧
      (∀ a∈E,a∈small (rate_top l)) ∧ Broad width l E ∧ Restorable l (N u X) E := by
  let S := insert (N u X) (Base l : Set (U u))
  obtain ⟨T,_,d,g,h⟩ := space (width:=width) l (SigmaSequence.seed l b) (Set.subset_insert _ _)
  let E := cl (S ∪ T)
  have r : S⊆(E : Set (U u)) := fun _ e => le_acl _ (subset_adjoin ℚ _ (.inl e))
  refine ⟨E,r (Set.mem_insert ..),fun _ a => r (.inr a),d,g,?_⟩
  intro m
  obtain ⟨W,L,t,k,p,q⟩ := h m
  have a : (Base l:Set (U u)) ⊆ (lookup l L:Set (U u)) :=
    fun x e => (lookup l L).algebraMap_mem (⟨x,e⟩ : Base l)
  change E≤ cl (insert (N u X) (Base l : Set (U u)) ∪ W ∪ (lookup l L : Set (U u))) at q
  rw [Set.insert_union,Set.insert_union,Set.union_right_comm,Set.union_eq_self_of_subset_left a] at q
  exact ⟨W,L,t,k,p,q⟩

#print axioms common
#print axioms broad
#print axioms space
#print axioms seed

end
end SigmaLagoon
