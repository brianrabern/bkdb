import Reverse.Reduction

/-! B nested-013. Edges are sets, as in the A-021 audit. Only the
ordinary graph case of the conclusion is needed by B reverse-006. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E F : Finset (Finset V)} {x y z w : V}

def Two (E : Finset (Finset V)) (S : Finset V) (v : V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ OAdj E v x ∧ OAdj E v y

def Triangle (E : Finset (Finset V)) (S : Finset V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, OAdj E x y ∧ OAdj E x z ∧ OAdj E y z

structure Chain (E : Finset (Finset V)) : Prop where
  two : ∀ {p x y z}, High E p → High E x → High E y → High E z →
    OAdj E p x → OAdj E p y → OAdj E p z → x ≠ y → x ≠ z → y ≠ z → False
  fan : ∀ {x y z w}, High E x → High E y → High E z →
    OAdj E x y → OAdj E x z → OAdj E y z →
    OAdj E w x → OAdj E w y → OAdj E w z → False
  cycles : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, High E x) →
    (∀ x ∈ S, Two E S x) → Triangle E S

structure Bound (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 5
  exR : ∃ v, Rem E 5 v
  deg6 : ∀ v, Rem E 5 v → hdeg E v ≤ 6

structure Hyp (E : Finset (Finset V)) : Prop extends Bound E where
  chain : Chain E

def Ind (E : Finset (Finset V)) : Prop :=
  ∀ F : Finset (Finset V), (verts F).card < (verts E).card → Hyp F → HasK6 F

def Five : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V] (E : Finset (Finset V)),
  Hyp E → HasK6 E

theorem Chain.transfer (k : Chain E) (hi : ∀ x, High F x → High E x)
    (edge : ∀ x y, High F x → High F y → OAdj F x y → OAdj E x y)
    (fan : ∀ x y z w, High F x → High F y → High F z →
     OAdj F x y → OAdj F x z → OAdj F y z →
     OAdj F w x → OAdj F w y → OAdj F w z → False) : Chain F := by
  refine ⟨?_,fun h i j => fan _ _ _ _ h i j,?_⟩
  · intro p x y z hp hx hy hz a b c
    exact k.two (hi _ hp) (hi _ hx) (hi _ hy) (hi _ hz)
      (edge _ _ hp hx a) (edge _ _ hp hy b) (edge _ _ hp hz c)
  · intro S n h u
    have l : ∀ x ∈ S, Two E S x := by
      intro x hx
      obtain ⟨y,hy,z,hz,ne,xy,xz⟩ := u x hx
      exact ⟨y,hy,z,hz,ne,edge _ _ (h x hx) (h y hy) xy,edge _ _ (h x hx) (h z hz) xz⟩
    have back : ∀ x ∈ S, ∀ y ∈ S, OAdj E x y → OAdj F x y := by
      intro x hx y hy xy
      obtain ⟨p,hp,q,hq,ne,a,b⟩ := u x hx
      by_cases e : p = y
      · exact e ▸ a
      by_cases d : q = y
      · exact d ▸ b
      have m := h x hx
      exact False.elim (k.two (hi _ m) (hi _ (h p hp)) (hi _ (h q hq)) (hi _ (h y hy))
        (edge _ _ m (h p hp) a) (edge _ _ m (h q hq) b) xy ne e d)
    obtain ⟨x,hx,y,hy,z,hz,p,q,r⟩ := k.cycles S n (fun _ v => hi _ (h _ v)) l
    exact ⟨x,hx,y,hy,z,hz,back _ hx _ hy p,back _ hx _ hz q,back _ hy _ hz r⟩

theorem Chain.mono (k : Chain E) (hi : ∀ x, High F x → High E x)
    (e : ∀ x y, High F x → OAdj F x y → OAdj E x y) : Chain F := by
  refine k.transfer hi (fun x y h _ => e x y h) ?_
  intro x y z w a b c p q r s t u
  exact k.fan (hi _ a) (hi _ b) (hi _ c) (e _ _ a p) (e _ _ a q) (e _ _ b r)
    (e _ _ a s.symm).symm (e _ _ b t.symm).symm (e _ _ c u.symm).symm

end BK9.Branch
