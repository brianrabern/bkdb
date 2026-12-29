import RotatePairs

/-! # A two-bit choice lemma

Let W be an additive space of possible changes to the requests.
If W and its 120-degree rotation together span the whole space,
then one element of W avoids a prescribed value in each coordinate.
-/
namespace ThreeEdges.Rotate
open Finset
open scoped Classical

def rot (x : Ink) := spin 1 x

theorem rot_zero : rot 0 = 0 := by decide
theorem rot_add : ∀ u v, rot (u+v) = rot u + rot v := by decide
theorem rot_twice : ∀ u, rot (rot u) = u + rot u := by decide

def proj (j : Bool) (x : Ink) : Ink := (if j then x.1 else x.2,0)

theorem proj_zero : ∀ i, proj i 0 = 0 := by decide
theorem proj_add : ∀ i x y, proj i (x+y) = proj i x + proj i y := by decide
theorem choose_bit : ∀ x y, x + rot y ≠ 0 → ∃ i, proj i x + rot (proj i y) ≠ 0 := by decide

variable {T : Type}

structure Full (W : Set (T → Ink)) : Prop where
  add : ∀ {f g}, f ∈ W → g ∈ W → f + g ∈ W
  onto : ∀ z : T → Ink, ∃ f ∈ W, ∃ g ∈ W, ∀ t, f t + rot (g t) = z t

variable {W : Set (T → Ink)}

noncomputable def pin (t : T) (j : Bool) (x : T → Ink) (s : T) :=
  if s = t then proj j (x t) else x s

theorem Full.pin_one (h : Full W) (t : T) : ∃ j, Full (pin t j '' W) := by
  classical
  let e : T → Ink := fun s => if s = t then (1,0) else (0,0)
  obtain ⟨x,a,y,b,m⟩ := h.onto e
  have eq : x t + rot (y t) ≠ 0 := by rw [m];simp [e]
  obtain ⟨j,n⟩ := choose_bit _ _ eq
  let V := pin t j '' W
  have add {f g} (u : f ∈ V) (v : g ∈ V) : f + g ∈ V := by
    obtain ⟨f,l,rfl⟩ := u
    obtain ⟨g,r,rfl⟩ := v
    refine ⟨_,h.add l r,?_⟩
    funext s
    by_cases d : s = t <;> simp [pin,proj_add,d]
  refine ⟨j,add,?_⟩
  let P := fun z : T → Ink => ∃ f ∈ V, ∃ g ∈ V, ∀ s, f s + rot (g s) = z s
  have sum {u v} (l : P u) (r : P v) : P (u + v) := by
    obtain ⟨f,a,g,b,p⟩ := l
    obtain ⟨d,c,q,k,w⟩ := r
    refine ⟨_,add a c,_,add b k,fun s => ?_⟩
    simp only [Pi.add_apply,rot_add,← p,← w]
    ac_rfl
  let u := fun s => pin t j x s + rot (pin t j y s)
  have old : P u := ⟨_,⟨x,a,rfl⟩,_,⟨y,b,rfl⟩,fun _ => rfl⟩
  have next : P (rot ∘ u) := by
    obtain ⟨f,l,g,r,p⟩ := old
    refine ⟨g,r,_,add l r,fun s => ?_⟩
    simp only [Function.comp_apply,← p,rot_add,Pi.add_apply,rot_twice]
    ac_rfl
  have nonzero : u t ≠ 0 := by simpa [u,pin] using n
  have away (s) (d : s ≠ t) : u s = 0 := by simp [u,pin,d,m,e]
  intro z
  obtain ⟨f,l,g,r,p⟩ := h.onto z
  let v := fun s => pin t j f s + rot (pin t j g s)
  have got : P v := ⟨_,⟨f,l,rfl⟩,_,⟨g,r,rfl⟩,fun _ => rfl⟩
  have elsewhere (s) (d : s ≠ t) : v s = z s := by simp [v,pin,d,p]
  have cases4 : ∀ a b c : Ink, a ≠ 0 →
      c = b ∨ c = b + a ∨ c = b + rot a ∨ c = b + a + rot a := by decide
  change P z
  rcases cases4 _ (v t) (z t) nonzero with k|k|k|k
  · have E : z = v := by
      funext s; by_cases d : s = t
      · exact d.symm ▸ k
      exact (elsewhere s d).symm
    exact E.symm ▸ got
  · have E : z = v + u := by
      funext s; by_cases d : s = t
      · subst s;exact k
      simp [away s d,elsewhere s d]
    exact E.symm ▸ sum got old
  · have E : z = v + rot ∘ u := by
      funext s; by_cases d : s = t
      · subst s;exact k
      simp [away s d,elsewhere s d,rot_zero]
    exact E.symm ▸ sum got next
  have E : z = v + u + rot ∘ u := by
    funext s; by_cases d : s = t
    · subst s;exact k
    simp [away s d,elsewhere s d,rot_zero]
  exact E.symm ▸ sum (sum got old) next

theorem avoid (A : Finset T) (h : Full W) (target : T → Ink)
    (thin : ∀ s ∉ A, ∀ f ∈ W, (f s).2 = 0) :
    ∃ f ∈ W, ∀ t, f t ≠ target t := by
  classical
  induction A using Finset.induction_on generalizing W target with
  | empty =>
    obtain ⟨f,a,g,b,p⟩ := h.onto (fun t => ((target t).1 + 1,0))
    refine ⟨f,a,fun t k => ?_⟩
    have rule : ∀ x y : Ink, y.2 = 0 → x + rot y ≠ (x.1 + 1,0) := by decide
    have e := p t
    rw [k] at e
    exact rule _ _ (thin _ (notMem_empty _) _ b) e
  | @insert t A n ih =>
    obtain ⟨j,k⟩ := h.pin_one t
    have s : ∀ i ∉ A, ∀ f ∈ pin t j '' W, (f i).2 = 0 := by
      rintro i l _ ⟨g,b,rfl⟩
      by_cases d : i = t
      · simp [pin,d,proj]
      simpa [pin,d] using thin i (by simp [d,l]) g b
    obtain ⟨_,⟨g,b,rfl⟩,p⟩ := ih k (pin t j target) s
    refine ⟨g,b,fun i e => p i ?_⟩
    by_cases d : i = t
    · subst i;simp [pin,e]
    simp [pin,d,e]

end ThreeEdges.Rotate
