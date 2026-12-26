import SigmaFrithAll

/-! A subpower shift preserves the obstruction to capturing all future divisors.
The shift itself can be included in a small list of labels, so equal labels
give identical shifts at both ends of the recurrence. -/

namespace SigmaCove
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain Broad)
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaForecast (Duo)
open SigmaViolet (Source)
open SigmaFalcon (Engine)
open SigmaRange (Dash)
open SigmaEagle (Prediction prepare)
open SigmaRoute (power)
open SigmaRobin (Window)
open SigmaMarsh (Sample)
open SigmaDahlia (Capture)
open SigmaEgret (labels MatchAt many)

variable {u : Ultrafilter ℕ} {V H K p x m r : ℕ → ℕ}
variable {T : Set (U u)} {z : U u} {d k n a : ℕ} {I : Type} [Fintype I] {Z : I → U u}
variable {G : ℕ → Engine I d} {D : ℕ → ℕ → Duo I}

theorem possible (s : Sample u x V H K p) (t : Dash u V m) :
    ∀ᶠ i in u,SigmaFrith.Possible (V i) (x (p i+m i)) (x (p i+m i+1)) :=
  SigmaFrith.possible s t

theorem broad (s : Sample u x V H K p) (t : Dash u V m) :
    Broad u V (fun i => x (p i+m i)) :=
  SigmaFrith.wide s t

lemma current_shift : current x (p+m) r=current x p (m+r) := by
  funext i
  simp only [current,Pi.add_apply,add_assoc]

lemma output_shift : outputs u x (p+m) r=outputs u x p (m+r) := by
  have e : after x (p+m) r=after x p (m+r) := by
    funext i
    simp only [after,Pi.add_apply,add_assoc]
  rw [outputs,outputs,e,current_shift]

lemma returns {A : Type} {c : ℕ → A} {P : ℕ → Prop}
    (s : Sample u x V H K p) (t : Dash u V m)
    (v : Small u V plain c) (w : ∀ᶠ i in u,P i) :
    ∃ h f : ℕ → ℕ,Dash u V h ∧
      ∀ᶠ i in u,0< h i ∧ P (f i) ∧ V (f i)=V i ∧ c (f i)=c i ∧
        (p+m) (f i)=(p+m) i+h i := by
  obtain ⟨h,f,b,y⟩ := s.returns (v.pair (t.small s.top)) w
  refine ⟨h,f,b,?_⟩
  filter_upwards [y] with i e
  obtain ⟨j,q,z,k,g⟩ := e
  obtain ⟨a,b⟩ := Prod.mk.inj k
  refine ⟨j,q,z,a,?_⟩
  simp only [Pi.add_apply,g,b,add_right_comm (p i) (h i) (m i)]

theorem source (s : Sample u x V H K p) (t : Dash u V m) (h : Capture s.top x (p+m)) :
    ∃ T,Source (SigmaRoute.top (by decide : 0< 2) s.top) x (p+m) T := by
  have a : 0<2 := by decide
  obtain ⟨T,t₀,b,c⟩ := h
  refine ⟨T,t₀,(SigmaRoute.field_power a s.top).mpr b,?_,?_⟩
  · intro j h z e
    exact (SigmaRoute.field_power a s.top).mpr
      (c ⟨j.val,(SigmaRoute.short a).mp j.property⟩ ((SigmaRoute.field_power a s.top).mp h) e)
  intro j z e
  rw [output_shift] at e
  obtain ⟨f,rfl,g⟩ := SigmaSounding.output s
    (j:=⟨m+j.val,t.add ((SigmaRoute.short a).mp j.property) s.top⟩) e
  refine ⟨f,?_,rfl⟩
  filter_upwards [g,s.top.eventually (eventually_ge_atTop 1)] with i h b
  change f i≤(V i^2)^5
  rw [←pow_mul]
  exact h.trans (Nat.pow_le_pow_right b (by decide))

lemma window (s : Sample u x V H K p) (t : Dash u V m) (d : 16≤ n) :
    Window u (power 2 V) x (p+m) n := by
  have a : 0<2 := by decide
  refine ⟨s.chain,?_,?_⟩
  · intro j
    rw [current_shift]
    refine ⟨current x p (m+j.val),?_,rfl⟩
    have z := SigmaSounding.size s ⟨m+j.val,t.add ((SigmaRoute.short a).mp j.property) s.top⟩
    filter_upwards [z,s.top.eventually (eventually_ge_atTop 1)] with i t b
    change current x p (m+j.val) i≤(V i^2)^5
    rw [←pow_mul]
    exact t.2.1.trans (Nat.pow_le_pow_right b (by decide))
  intro j
  filter_upwards [SigmaSounding.shapes s (t.add ((SigmaRoute.short a).mp j.property) s.top),
    s.top.eventually (eventually_ge_atTop 1)] with i v b
  rw [current_shift]
  refine ⟨_,_,?_,v⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 8≠0)).mp
  exact (SigmaHeron.upper d (power 2 V) i).trans (Nat.pow_le_pow_right b (by decide : 2≤8))

theorem realize (s : Sample u x V H K p) (t : Dash u V m) (cap : Capture s.top x (p+m)) :
    ∃ (T : Set (U u)) (k n : ℕ) (I : Type) (_ : Fintype I) (Z : I → U u)
      (d : ℕ) (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (a : ℕ),
      Prediction (SigmaRoute.top (by decide : 0<2) s.top) x (p+m) T k n Z G D a := by
  obtain ⟨T,v⟩ := source s t cap
  obtain ⟨T,k,I,i,Z,w⟩ := SigmaViolet.frame v
  obtain ⟨d,C,h⟩ := SigmaHeron.plan w
  obtain ⟨S,Y,g⟩ := prepare h (window s t h.size)
  obtain ⟨D,f⟩ := g.program
  obtain ⟨a,b⟩ := f.interval w.free g.window
  exact ⟨T,k,_,I,i,Z,d,_,D,a,w,h.size,fun _ => rfl,f,b⟩

theorem recurrence (s : Sample u x V H K p) (t : Dash u V m)
    (r : Prediction (SigmaRoute.top (by decide : 0<2) s.top) x (p+m) T k n Z G D a) :
    ∃ (B : ℕ → I → ℕ) (h f : ℕ → ℕ),(∀ j,Dash u (power 2 V) (fun i => B i j)) ∧
      Dash u (power 2 V) h ∧
      ∀ᶠ i in u,MatchAt (power 2 V) x (p+m) Z G D a B h f i := by
  have q : 0<2 := by decide
  obtain ⟨B,e,g,v⟩ := labels r.frame
  have c := (SigmaRoute.lists q).mp ((r.program.1.pair r.program.2.1).pair g)
  obtain ⟨h,f,w,y⟩ := returns s t c (v.and r.works)
  refine ⟨B,h,f,e,(SigmaRoute.short q).mpr w,?_⟩
  filter_upwards [y] with i u₀
  obtain ⟨pos,⟨tag,good⟩,z,j,b⟩ := u₀
  have d := congrArg Prod.fst j
  refine ⟨pos,b,congrArg Prod.fst d,congrArg Prod.snd d,congrArg Prod.snd j,tag,?_⟩
  simpa only [SigmaRoute.power,z] using good

theorem obstruction (s : Sample u x V H K p) (t : Dash u V m) :
    ¬Capture s.top x (fun i => p i+m i) := by
  intro cap
  obtain ⟨T,k,n,I,i,Z,d,G,D,a,r⟩ := realize s t cap
  obtain ⟨B,h,f,b,w,y⟩ := recurrence s t r
  exact SigmaCondor.contradiction s.chain (SigmaRoute.top (by decide : 0<2) s.top)
    w (y.mono fun _ j => j.pos) (many r y w b)

#print axioms possible
#print axioms broad
#print axioms current_shift
#print axioms output_shift
#print axioms returns
#print axioms source
#print axioms window
#print axioms realize
#print axioms recurrence
#print axioms obstruction

end
end SigmaCove
