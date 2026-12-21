import SigmaDahliaPaper

/-! Simultaneous propagation over the table constant field. -/

/-! A fixed finite set of bounded height costs only a fixed amount, independently of multiplicities. -/

namespace SigmaZinnia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
open SigmaOrchid (Marked)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
open SigmaMyrtle (key push)
open SigmaOrchid (Closed forward)
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open Real (log)
variable {β γ ε : ℝ}

lemma with_zero (h : Fuel l S β) : Fuel l (insert 0 S) β := by
  refine ⟨?_,?_⟩
  · rintro _ (rfl|e)
    · exact zero_mem _
    exact h.1 _ e
  intro I _ z g e
  apply h.2 _ e
  rintro _ ⟨i,rfl⟩
  exact (Set.mem_insert_iff.mp (g (Set.mem_range_self i))).resolve_left (e.ne_zero i)

lemma finite (l : Tendsto V u atTop) (h : S.Finite)
    (b : ∀ z∈S,z∈small (rate_top l)) : ∃ β : ℝ,0≤β ∧ Fuel l S β := by
  induction S,h using Set.Finite.induction_on with
  | empty => exact ⟨0,le_rfl,(zero_fuel l).restrict (Set.empty_subset _)⟩
  | @insert z S _ _ ih =>
    obtain ⟨β,t,g⟩ := ih (fun y e => b y (.inr e))
    by_cases w : z=0
    · subst z
      exact ⟨β,t,with_zero g⟩
    have j := b z (Set.mem_insert _ _)
    obtain ⟨C,k⟩ := mem_bddHeight.mp j
    have n : ∀ᶠ i in u,z.rep i≠0 :=
      mk_ne_zero.mp (show liftQ u z.rep≠0 by rwa [mk_rep])
    have a : 0≤ 2*max C 0 := by positivity
    refine ⟨_,add_nonneg t a,g.insert j a ?_⟩
    filter_upwards [k,n,(rate_top l).eventually (eventually_ge_atTop 0)] with i v e r
    have p := cost_pow e 1
    rw [pow_one] at p
    rw [mul_assoc]
    exact p.trans (mul_le_mul_of_nonneg_left
      (v.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) r)) (by norm_num))

#print axioms with_zero
#print axioms finite
end
end SigmaZinnia

/-! Adjoin the starting values of an arbitrary finite number of copies at a linear cost. -/

namespace SigmaZinnia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
open SigmaOrchid (Marked)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
open SigmaMyrtle (key push)
open SigmaOrchid (Closed forward)
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open Real (log)
variable {β γ ε : ℝ}
variable {X : ℕ → ℕ} {n : ℕ}

lemma add (h : Fuel l S β) (d : ∀ᶠ j in u,0< X j ∧ X j≤ V j^n) :
    Fuel l (insert (N u X) S) (β+n) := by
  have v : ∀ᶠ j in u,height ((N u X).rep j) ≤ n*rate V j ∧
      cost ((N u X).rep j) ≤ n*rate V j := by
    filter_upwards [d,eventually_rep_mk u (fun i => (X i:ℚ))] with j a e
    rw [show (N u X).rep j=(X j:ℚ) from e,log_nat a.1.ne']
    have k := Real.log_le_log (by exact_mod_cast a.1 : (0:ℝ)< X j) (Nat.cast_le.mpr a.2)
    rw [Nat.cast_pow,Real.log_pow] at k
    exact ⟨k,(cost_rad a.1).trans ((log_le_nat (show 0< rad (X j) from Nat.radical_pos _)
      (Nat.le_of_dvd a.1 UniqueFactorizationMonoid.radical_dvd_self)).trans k)⟩
  exact h.insert (a:=N u X)
    (mem_bddHeight.mpr ⟨(n:ℝ),v.mono fun _ e => e.1⟩) (Nat.cast_nonneg n)
    (v.mono fun _ e => e.2)

lemma copies {I : Type} (h : Fuel l S β) (f : I → ℕ → ℕ)
    (d : ∀ i,∀ᶠ j in u,0< f i j ∧ f i j≤ V j^n) (H : Finset I) :
    Fuel l (S ∪ (N u ∘ f) '' (H : Set I)) (β+H.card*n) := by
  induction H using Finset.induction_on with
  | empty => simpa using h
  | @insert i t w ih =>
    rw [coe_insert,Set.image_insert_eq,Set.union_insert,card_insert_of_notMem w,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact add ih (d i)

#print axioms add
#print axioms copies
end
end SigmaZinnia

/-! Count independent elements in an algebraic closure by the number of generators. -/

namespace SigmaZinnia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
open SigmaOrchid (Marked)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
open SigmaMyrtle (key push)
open SigmaOrchid (Closed forward)
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open Real (log)
variable {β γ ε : ℝ}
open Module KaehlerDifferential OAI.NumberTheory.Transcendence.FieldDerivation

lemma dimension {I : Type} [Fintype I] {a : I → U u} {F : Finset (U u)}
    (t : AlgebraicIndependent ℚ a) (h : ∀ i,a i∈cl (F : Set (U u))) :
    Fintype.card I≤ F.card := by
  let W := dSpan ℚ (F : Set (U u))
  have : FiniteDimensional (U u) W :=
    Module.Finite.span_of_finite _ (F.finite_toSet.image _)
  let f : I → W := fun i => ⟨KaehlerDifferential.D ℚ (U u) (a i),mem_dSpan.mpr (h i)⟩
  have e : LinearIndependent (U u) f :=
    LinearIndependent.of_comp W.subtype (ai_iff_li_differential.mp t)
  refine e.fintype_card_le_finrank.trans ?_
  let g : F → Ω[(U u)⁄ℚ] := fun i => KaehlerDifferential.D ℚ (U u) i.val
  have r : W=Submodule.span (U u) (Set.range g) := by
    unfold W dSpan
    congr 1
    ext z
    exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩,fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩⟩
  rw [r]
  simpa [Set.finrank] using finrank_range_le_card (R:=U u) g

#print axioms dimension
end
end SigmaZinnia

/-! A bounded cost per starting point gives a linear number of generators even with shared extra constants. -/

namespace SigmaZinnia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
open SigmaOrchid (Marked)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
open SigmaMyrtle (key push)
open SigmaOrchid (Closed forward)
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open Real (log)
variable {β γ ε : ℝ}

theorem linear (l : Tendsto V u atTop) (miss : ∀ i,¬Squarefree (x i)) :
    ∃ k : ℕ,∀ S : Set (U u),S.Finite → (∀ a∈S,a∈small (rate_top l)) →
      ∃ m : ℕ,∀ h : Fin m → ℕ → ℕ,(∀ j,∀ᶠ i in u,0< h j i ∧ h j i≤ V i^7) →
      ∃ T : Finset (U u),T.card < m*k ∧ Closed l x (cl (T : Set (U u))) ∧
        S⊆(cl (T : Set (U u)) : Set (U u)) ∧ ∀ j,N u (h j)∈cl (T : Set (U u)) := by
  obtain ⟨ε,p,b,j⟩ := SigmaJasmine.gain l miss
  obtain ⟨d,t⟩ := exists_nat_gt (16/ε)
  have e := (div_lt_iff₀ p).mp t
  refine ⟨d+2,?_⟩
  intro S fin bound
  obtain ⟨β,_,g⟩ := finite l fin bound
  obtain ⟨r,y⟩ := exists_nat_gt β
  let m := fin.toFinset.card+r+1
  have h₁ : fin.toFinset.card< m := by unfold m;omega
  have h₂ : 0<(m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h₁
  have h₃ : β<(m:ℝ) := y.trans_le (by exact_mod_cast (by unfold m;omega : r≤ m))
  refine ⟨m,?_⟩
  intro f a
  let R := univ.image (N u ∘ f)
  have w := copies g f a univ
  rw [card_univ,Fintype.card_fin,Nat.cast_ofNat,←coe_image] at w
  have z : 2*(β+(m:ℝ)*7)< ((m*d:ℕ):ℝ)*ε := by
    rw [Nat.cast_mul,mul_assoc]
    linarith only [h₃,mul_lt_mul_of_pos_left e h₂]
  obtain ⟨T,k,_,q⟩ := SigmaOrchid.stop w b.le z
  refine ⟨fin.toFinset ∪ R ∪ T,?_,?_⟩
  · apply (card_union_le _ _).trans_lt
    apply (Nat.add_le_add (card_union_le _ _) k).trans_lt
    have r₀ : R.card≤ m := card_image_le.trans (by simp)
    rw [Nat.mul_add]
    omega
  rw [coe_union,coe_union,fin.coe_toFinset]
  refine ⟨q.closed b.le j,fun _ h => le_acl _ (subset_adjoin _ _ (.inl (.inl h))),?_⟩
  intro i
  exact le_acl _ (subset_adjoin _ _ (.inl (.inr (mem_image_of_mem _ (mem_univ i)))))

#print axioms linear
end
end SigmaZinnia

/-! Independent copies of the long initial tuple outnumber the generators needed to recover them. -/

namespace SigmaZinnia
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
open SigmaOrchid (Marked)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
open SigmaMyrtle (key push)
open SigmaOrchid (Closed forward)
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open Real (log)
variable {β γ ε : ℝ}
open SigmaDahlia (Sequence Bundle Capture)

lemma labels (b : Bundle l x p A B f y D v t) (k : ℕ) :
    ∀ z∈pull b.samples.head '' D k,z∈small (rate_top (b.scale.top.comp b.samples.head)) := by
  rintro _ ⟨a,e,rfl⟩
  apply SigmaDouble.along_map (l:=b.scale.top)
  apply SigmaRoute.height l b.scale.top (k:=2) (b.scale.window.mono fun _ h => h.wide)
  exact (SigmaTables.mem_constants.mp (b.inputs.shared k e)).1

lemma starting (s : Sample u x V H K p) (b : Bundle s.top x p A B f y D v t) (q : Choice t) :
    ∀ᶠ i in v,0< (origin x p ∘ index t q) i ∧
      (origin x p ∘ index t q) i≤ (level A B ∘ first t) i^7 := by
  filter_upwards [(b.samples.projects q).eventually b.scale.window] with i e
  simp only [Function.comp_apply,←b.samples.scale q]
  refine ⟨lt_trans zero_lt_one (s.chain.gt _),?_⟩
  simpa only [SigmaIris.level,origin,add_zero] using e.cap 0 (Nat.zero_le _)

lemma conflict (s : Sample u x V H K p) (miss : ∀ i,¬Squarefree (x i))
    (b : Bundle s.top x p A B f y D v t) : False := by
  obtain ⟨k,g⟩ := linear (b.scale.top.comp b.samples.head) miss
  obtain ⟨m,h⟩ := g _ ((b.inputs.finite k).image (pull b.samples.head)) (labels b k)
  obtain ⟨q,e⟩ := b.samples.free k m
  obtain ⟨T,t,c,d,a⟩ := h (fun j => origin x p ∘ index _ (q j)) (fun j => starting s b (q j))
  have j := dimension (F:=T) e (fun w =>
    b.inside s (q w.1) c (k:=k) (fun z l => d ⟨z,l,rfl⟩)
      (by rw [show pull (b.samples.projects (q w.1)) (N u (origin x p))=_
        from pull_at (b.samples.projects (q w.1)) (origin x p)];exact a w.1)
      w.2.val w.2.isLt)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at j
  exact t.not_ge j

theorem capture (s : Sample u x V H K p) (miss : ∀ i,¬Squarefree (x i)) :
    Capture s.top x p := by
  by_contra e
  obtain ⟨f,y,a⟩ := SigmaDahlia.obstruction s e
  obtain ⟨A,B,D,v,t,b⟩ := SigmaDahlia.bundle s a
  exact conflict s miss b

#print axioms labels
#print axioms starting
#print axioms conflict
#print axioms capture
end
end SigmaZinnia
