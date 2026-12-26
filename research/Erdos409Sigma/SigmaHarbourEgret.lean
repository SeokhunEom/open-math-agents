import SigmaHarbourPredict
import SigmaHarbourIbis

/-! A listed prediction for a three-slot sample determines the same
linear shift on every subsequent divisor list. -/

namespace SigmaHarbourEgret
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaWidePath (Tables)
open SigmaProbes (sample)
open SigmaForecast (Vec Duo)
open SigmaHolm (Engine input divs Prediction Program Correct)
open SigmaFinch (read Displays)
open SigmaRange (Dash)
open SigmaEagle (tail)
open SigmaEgret (Tagged labels turn Moves transport read_turn)
open SigmaShale (Pattern Many)
variable {u : Ultrafilter ℕ} {V H K p x b : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {d k m a : ℕ} {I : Type} [Fintype I] {Z : I → U u}
variable {G : ℕ → Engine I d} {D : ℕ → ℕ → Duo I}
variable {B : ℕ → I → ℕ} {h f : ℕ → ℕ} {C : ℕ → I → Vec I}

structure MatchAt (V x p : ℕ → ℕ) (Z : I → U u)
    (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (a : ℕ)
    (B : ℕ → I → ℕ) (h f : ℕ → ℕ) (i : ℕ) : Prop where
  pos : 0< h i
  shift : p (f i)=p i+h i
  same : G (f i)=G i
  path : D (f i)=D i
  labels : B (f i)=B i
  tagged : Tagged x p Z B (f i)
  good : ∀ j : ℕ,j^(a+1)≤ V i → Correct V x p Z G D (f i) j

theorem recurrence (s : SigmaHarbour.Sample u x V H K p)
    (r : Prediction (SigmaRoute.top (by decide : 0<2) s.top) x p T k m Z G D a) :
    ∃ (B : ℕ → I → ℕ) (h f : ℕ → ℕ),(∀ j,Dash u (SigmaRoute.power 2 V) (fun i => B i j)) ∧
      Dash u (SigmaRoute.power 2 V) h ∧
      ∀ᶠ i in u,MatchAt (SigmaRoute.power 2 V) x p Z G D a B h f i := by
  have t : 0<2 := by decide
  obtain ⟨B,e,g,v⟩ := labels r.frame
  have c := (SigmaRoute.lists t).mp ((r.program.1.pair r.program.2.1).pair g)
  obtain ⟨h,f,w,y⟩ := s.returns c (v.and r.works)
  refine ⟨B,h,f,e,(SigmaRoute.short t).mpr w,?_⟩
  filter_upwards [y] with i q
  obtain ⟨pos,⟨tag,good⟩,z,j,b⟩ := q
  have d := congrArg Prod.fst j
  refine ⟨pos,b,congrArg Prod.fst d,congrArg Prod.snd d,congrArg Prod.snd j,tag,?_⟩
  simpa only [SigmaRoute.power,z] using good

lemma column (r : Prediction l x p T k m Z G D a)
    (y : ∀ᶠ i in u,MatchAt V x p Z G D a B h f i) (w : Dash u V h)
    (j : I) (b : Dash u V (fun i => B i j)) :
    ∃ A : ℕ → Vec I,Small u V plain A ∧ ∀ᶠ i in u,read Z i (A i)=sample Z (f i) j := by
  let g := fun i => h i+B i j
  have e : Dash u V g := w.add b l
  let R := fun i => divs (G i) (D i) (g i)
  have v : ∀ᶠ i in u,∃ z∈R i,read Z i z=sample Z (f i) j := by
    filter_upwards [y,r.works,e (a+1)] with i t s p₁
    obtain ⟨z,v,u₁⟩ := t.tagged j
    rw [u₁]
    apply (s _ p₁).round.display.2
    simpa only [tail,t.labels,t.shift,Nat.add_assoc,g] using v
  choose! A m₁ m₂ using fun i (q : ∃ z∈R i,read Z i z=sample Z (f i) j) => q
  exact ⟨A,SigmaFinch.select l (r.program.listed l e)
    (c:=128) (.of_forall fun _ => SigmaHolm.card _ _ _) (v.mono m₁),v.mono m₂⟩

theorem matrix (r : Prediction l x p T k m Z G D a)
    (y : ∀ᶠ i in u,MatchAt V x p Z G D a B h f i) (w : Dash u V h)
    (b : ∀ j,Dash u V (fun i => B i j)) :
    ∃ C : ℕ → I → Vec I,Small u V plain C ∧
      ∀ᶠ i in u,∀ j,read Z i (C i j)=sample Z (f i) j := by
  choose A m₁ m₂ using fun j => column r y w j (b j)
  exact ⟨fun i j => A j i,tuple m₁,eventually_all.mpr m₂⟩

lemma disjoint_read (s : Program u V x p Z G D) (w : LinearIndependent (Tables l) Z)
    (c : Small u V plain C) (t : Dash u V h) (j : Dash u V b) :
    ∀ᶠ i in u,Set.InjOn (read Z i)
      (divs (G i) (D i) (h i+b i) ∪ (divs (G i) (D i) (b i)).image (turn (C i)) :
        Finset (Vec I)) := by
  let R := fun i => divs (G i) (D i) (h i+b i) ∪
    (divs (G i) (D i) (b i)).image (turn (C i))
  have r : Small u V plain R :=
    ((s.listed l (t.add j l)).pair ((s.listed l j).pair c)).map fun a =>
      a.1 ∪ a.2.1.image (turn a.2.2)
  apply SigmaFinch.distinct l w r (c:=256)
  exact Eventually.of_forall fun i => (card_union_le _ _).trans (Nat.add_le_add
    (SigmaHolm.card _ _ _) (card_image_le.trans (SigmaHolm.card _ _ _)))

lemma agree (s : Program u V x p Z G D) (w : LinearIndependent (Tables l) Z)
    (c : Small u V plain C) (t : Dash u V h) (j : Dash u V b) :
    ∀ᶠ i in u,
      let A := input (G i) (D i)
      read Z i (turn (C i) (A (b i)))=read Z i (A (h i+b i)) →
        turn (C i) (A (b i))=A (h i+b i) := by
  have r : Small u V plain (fun i => turn (C i) (input (G i) (D i) (b i))) :=
    (c.pair (s.listed_input l j)).map fun q => turn q.1 q.2
  exact SigmaFinch.listed_eq w r (s.listed_input l (t.add j l))

structure Shift (G : Engine I d) (D : ℕ → Duo I) (C : I → Vec I) (h j : ℕ) : Prop where
  state : turn C (input G D j)=input G D (h+j)
  rows : Moves (turn C) (divs G D j) (divs G D (h+j))

lemma shift (r : Prediction l x p T k m Z G D a)
    (y : ∀ᶠ i in u,MatchAt V x p Z G D a B h f i) (w : Dash u V h)
    (c : Small u V plain C) (v : ∀ᶠ i in u,∀ j,read Z i (C i j)=sample Z (f i) j)
    (t : Dash u V b) : ∀ᶠ i in u,Shift (G i) (D i) (C i) (h i) (b i) := by
  filter_upwards [y,v,r.works,t (a+1),w.add t l (a+1),
    disjoint_read r.program r.frame.free c w t,agree r.program r.frame.free c w t]
    with i s e g q k₁ z u₁
  have v₁ := s.good _ q
  have v₂ := g _ k₁
  have y₁ : Displays (read Z (f i)) (divs (G (f i)) (D (f i)) (b i)) (tail x p (f i) (b i)) :=
    v₁.round.display
  have y₂ := v₁.injective
  have y₃ := v₁.round.input
  have d : tail x p (f i) (b i)=tail x p i (h i+b i) := by
    simp only [tail,s.shift,Nat.add_assoc]
  rw [s.same,s.path,d] at y₁ y₃
  rw [s.same,s.path] at y₂
  refine ⟨u₁ ?_,transport y₁ v₂.round.display (read_turn e) y₂ z⟩
  rw [read_turn e]
  exact y₃.trans v₂.round.input.symm

lemma model {i : ℕ} {w y Q : ℕ} {C : I → Vec I}
    (s : ∀ j≤ y,Correct V x p Z G D i j) (v : ∀ j≤ y,Shift (G i) (D i) C w j)
    (e : Q≤(G i).low) : Pattern I (tail x p i) (V i^5) Q w y := by
  refine ⟨input (G i) (D i),divs (G i) (D i),C,sample Z i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun j t => (s j t).bound
  · exact fun j t q k m => e.trans_lt ((s j t).round.rough q k m)
  · exact fun j _ => SigmaHolm.card _ _ j
  · exact fun j t => (s j t).round.input
  · exact fun j t => (s j t).round.display
  · exact fun j t => (s j t).injective
  · exact fun j t => (v j t).state
  exact fun j t => (v j t).rows

lemma many (r : Prediction l x p T k m Z G D a)
    (y : ∀ᶠ i in u,MatchAt V x p Z G D a B h f i) (w : Dash u V h)
    (g : ∀ j,Dash u V (fun i => B i j)) : Many I u V x p h := by
  obtain ⟨C,c,e⟩ := matrix r y w g
  intro b t n j
  have s := SigmaRepeat.allShort (S:=fun i q => Shift (G i) (D i) (C i) (h i) q)
    (fun _ v => shift r y w c e v) j
  filter_upwards [s,r.works,j (a+1),t m] with i v y₁ p₁ p₂
  apply model (G:=G) (D:=D) (Z:=Z) _ v
  · rw [r.cut]
    have e : 16≤ m := r.large
    exact ((Nat.le_nthRoot_iff (by omega : m≠0)).mpr p₂).trans (Nat.le_self_pow (by decide : 2≠0) _)
  exact fun q f => y₁ q ((Nat.pow_le_pow_left f _).trans p₁)

theorem impossible (s : SigmaHarbour.Sample u x V H K p)
    (r : Prediction (SigmaRoute.top (by decide : 0<2) s.top) x p T k m Z G D a) : False := by
  obtain ⟨B,h,f,b,w,y⟩ := recurrence s r
  exact SigmaHarbourIbis.contradiction s.chain (SigmaRoute.top (by decide : 0<2) s.top)
    w (y.mono fun _ i => i.pos) (many r y w b)

#print axioms MatchAt
#print axioms recurrence
#print axioms column
#print axioms matrix
#print axioms disjoint_read
#print axioms agree
#print axioms Shift
#print axioms shift
#print axioms model
#print axioms many
#print axioms impossible

end
end SigmaHarbourEgret
