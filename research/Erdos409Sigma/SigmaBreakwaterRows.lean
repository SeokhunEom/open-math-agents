import SigmaBreakwaterAll
import SigmaRoadsteadClean

/-! Pass the motion to the joined sample. The clean three-prime hypotheses
are needed only on the joined sample itself. -/

namespace SigmaBreakwater
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical Topology
open SigmaLookup (Base)
open SigmaBracketBound (baseField)
open SigmaEcho (together join tends Motion Operates Control Low within family combine
  neq below motion negligible controlled action_add action_mul localRing)
open SigmaWren (square mix)
open SigmaEstuary (Packet packets)
open SigmaContact (source)
open SigmaSycamore (pair)
open SigmaCoast (Moving)
open SigmaRoadstead (Clean)

def Universal : Prop :=
  ∀ {u : Ultrafilter ℕ} {M a q r y V : ℕ → ℕ} {x : U u}
    {H F : Subfield (U u)} {D : U u → U u} (l : Tendsto M u atTop),
    Packet 8 u M a q r y → (∀ᶠ i in u,(a i).Prime) → Clean l V a q r →
    x≠0 → square u a q r y → Motion H D x a q r y → F≤ Base l → F≤ H → x∈F →
    Operates F (localRing H y) D →
    ¬ AlgebraicIndependent (baseField l) (pair (source (N u a) (N u q) (N u r)) (N u q))

variable {u v : Ultrafilter ℕ} {M V : ℕ → ℕ}

section
variable {a q r y : ℕ → ℕ → ℕ}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}

theorem vanishing (hdep : Universal) (l : Tendsto M u atTop)
    (h : Tendsto ε v (nhds 0)) (p₀ : ∀ i,0<ε i)
    (g : ∀ᶠ i in v,Packet 8 u M (a i) (q i) (r i) (y i))
    (pa : ∀ᶠ i in together v u,(join a i).Prime)
    (clean : Clean (tends v l) V (join a) (join q) (join r))
    (n : ∀ᶠ i in v,s i≠0) (o : ∀ᶠ i in v,square u (a i) (q i) (r i) (y i))
    (m : ∀ᶠ i in v,Motion (G i) (D i) (s i) (a i) (q i) (r i) (y i))
    (c : ∀ᶠ i in v,Control M (ε i) (G i) (D i))
    (b : ∀ᶠ i in v,Low u M (ε i) (s i)) :
    let U₀ := together v u
    ¬AlgebraicIndependent (baseField (tends v l))
      (pair (source (N U₀ (join a)) (N U₀ (join q)) (N U₀ (join r))) (N U₀ (join q))) := by
  dsimp only
  have t := SigmaEcho.top v l p₀
  have w := motion m
  have i := below (tends v l) t (negligible l h)
  have op := Operates.of_motion w (action_add v D) (action_mul v D)
    (fun _ a z => controlled t c a z)
  have z : combine v u s∈small t :=
    (within t).mpr ⟨1,by simpa only [one_mul,Low] using b⟩
  exact hdep (tends v l) (packets g) pa clean (neq.mpr n) (mix o) w
    (F:=family v G ⊓ small t) (inf_le_right.trans i) inf_le_left ⟨w.ms,z⟩ op

theorem row_limit (hdep : Universal) (l : Tendsto M u atTop)
    (h : Tendsto ε v (nhds 0)) (p₀ : ∀ i,0<ε i)
    (pa : ∀ᶠ i in together v u,(join a i).Prime)
    (clean : Clean (tends v l) V (join a) (join q) (join r))
    (w : ∀ i,Moving l (ε i) (a i) (q i) (r i) (y i)) :
    let U₀ := together v u
    ¬AlgebraicIndependent (baseField (tends v l))
      (pair (source (N U₀ (join a)) (N U₀ (join q)) (N U₀ (join r))) (N U₀ (join q))) := by
  choose H₀ D₀ s₀ n m c b using fun i => (w i).moves
  exact vanishing hdep l h p₀ (.of_forall fun i => (w i).packet) pa clean (.of_forall n)
    (.of_forall fun i => (w i).sq) (.of_forall m) (.of_forall c) (.of_forall b)

end

variable {a q r y : ℕ → ℕ} {l : Tendsto M u atTop}

theorem dependent (hdep : Universal) (bank : Bank l a q r y)
    (pa : ∀ᶠ i in u,(a i).Prime) (t : Clean l V a q r) :
    ¬AlgebraicIndependent (baseField l) (pair (N u V) (N u q)) := by
  obtain ⟨w,s,W,L,ε,A,Q,R,Y,rfl,rfl,rfl,rfl,rfl,rfl,h,p,b,_⟩ := bank
  rw [t.eq]
  exact row_limit hdep L h p pa t b

#print axioms Universal
#print axioms vanishing
#print axioms row_limit
#print axioms dependent

end
end SigmaBreakwater

