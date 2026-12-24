import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-! A cut with no forced crossing link in a graph of selectable edges. -/
namespace TripleGuard
open Finset
abbrev C := Fin 3
variable {V R U : Type}
open scoped Classical

structure Board (V R U : Type) where
  inc : V → Finset R
  label : R → U
  port : R → C
  ends : ∀ e a b c, e ∈ inc a → e ∈ inc b → e ∈ inc c → a ≠ b → c = a ∨ c = b
  degree : ∀ a, (inc a).card ≤ 4
  pick : U → C
  clean : ∀ e f, label e = label f → port e = pick (label e) →
    port f = pick (label f) → e = f

namespace Board
variable (D : Board V R U)

def Cross (A : Finset V) (e : R) :=
  ∃ v ∈ A, ∃ w ∉ A, e ∈ D.inc v ∧ e ∈ D.inc w

def Block (A : Finset V) (g : U) :=
  ∀ p, ∃ e, D.Cross A e ∧ D.label e = g ∧ D.port e = p

def Live (A : Finset V) (g : U) :=
  ∃ e, D.label e = g ∧ D.port e = D.pick g ∧ ∃ w ∉ A, e ∈ D.inc w

/-- Earlier vertices see only selectors whose chosen edge is internal.
At the last vertex there are at most three remaining incidences. -/
def Front (A : Finset V) (v : V) (E : Finset R) :=
  v ∈ A ∧ E ⊆ D.inc v ∧ E.card ≤ 3 ∧
  ∀ w ∈ A, ∀ e ∈ D.inc w, D.Live A (D.label e) → e ∈ E

theorem label_all (A : Finset V) (g : U) (b : D.Block A g)
    (E : Finset R) (size : E.card ≤ 3)
    (sub : ∀ e, D.Cross A e → D.label e = g → e ∈ E) :
    E.card = 3 ∧ ∀ e ∈ E, D.label e = g := by
  classical
  choose row hc hl hp using b
  have inj : Function.Injective row := fun {i j} h =>
    (hp i).symm.trans ((congrArg D.port h).trans (hp j))
  have s : univ.image row ⊆ E := by
    intro e he
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    exact sub _ (hc p) (hl p)
  have card : (univ.image row).card = 3 := by rw [card_image_of_injective _ inj,card_univ]; rfl
  have eq := eq_of_subset_of_card_le s (by omega)
  rw [← eq]
  refine ⟨card,?_⟩
  intro e he
  obtain ⟨p,_,rfl⟩ := mem_image.mp he
  exact hl p

theorem advance {A : Finset V} {v : V} {E : Finset R} {g : U}
    (inv : D.Front A v E) (b : D.Block A g) :
    ∃ w ∉ A, ∃ e ∈ D.inc w, D.label e = g ∧ e ∈ E ∧ E.card = 3 ∧
      (∀ f ∈ E, D.label f = g) ∧
      (∀ B : Finset V, v ∈ B → w ∈ B → ¬ D.Block B g) ∧
      ∃ F, D.Front (insert w A) w F := by
  classical
  obtain ⟨va,sub,size,last⟩ := inv
  obtain ⟨e,⟨x,xa,w,wa,xe,we⟩,eg,ep⟩ := b (D.pick g)
  have live : D.Live A g := ⟨e,eg,ep,w,wa,we⟩
  have take (f : R) (c : D.Cross A f) (fg : D.label f = g) : f ∈ E := by
    obtain ⟨y,ya,_,_,yf,_⟩ := c
    exact last y ya f yf (fg.symm ▸ live)
  obtain ⟨three,all⟩ := D.label_all A g b E size take
  have ee := last x xa e xe (eg.symm ▸ live)
  have gone (B : Finset V) (vb : v ∈ B) (wb : w ∈ B) : ¬ D.Live B g := by
    rintro ⟨f,fg,fp,u,ub,uf⟩
    have eq := D.clean e f (eg.trans fg.symm) (by rw [eg,ep]) (by rw [fg,fp])
    subst f
    have ne : v ≠ w := by rintro rfl; contradiction
    rcases D.ends e v w u (sub ee) we uf ne with rfl|rfl <;> contradiction
  refine ⟨w,wa,e,we,eg,ee,three,all,?_,(D.inc w).erase e,mem_insert_self _ _,
    erase_subset _ _,?_,?_⟩
  · intro B vb wb block
    obtain ⟨f,⟨_,_,u,ub,_,fu⟩,fg,fp⟩ := block (D.pick g)
    exact gone B vb wb ⟨f,fg,fp,u,ub,fu⟩
  · have := D.degree w
    have := card_erase_add_one we
    omega
  · intro u hu f hf lf
    have ne : D.label f ≠ g := fun fg =>
      gone _ (mem_insert_of_mem va) (mem_insert_self w A) (fg ▸ lf)
    rcases mem_insert.mp hu with rfl|ua
    · exact mem_erase.mpr ⟨fun eq => ne (eq.symm ▸ eg),hf⟩
    have old : D.Live A (D.label f) := by
      obtain ⟨a,h,k,y,hy,ay⟩ := lf
      exact ⟨a,h,k,y,fun ya => hy (mem_insert_of_mem ya),ay⟩
    exact (ne (all f (last u ua f hf old))).elim


/-- If all separating cuts are blocked, the same selector controls
all three incidences at both ends. -/
theorem common [Fintype V] (a b : V) (ne : a ≠ b)
    (ha : (D.inc a).card ≤ 3) (hb : (D.inc b).card ≤ 3)
    (blocked : ∀ A : Finset V, (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) → ∃ g, D.Block A g) :
    ∃ g, (∀ e ∈ D.inc a, D.label e = g) ∧ (∀ e ∈ D.inc b, D.label e = g) := by
  classical
  let bags := univ.filter (fun A : Finset V => a ∈ A ∧ b ∉ A ∧ ∃ v E, D.Front A v E)
  have start : ({a} : Finset V) ∈ bags := by
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,by simpa using Ne.symm ne,
      a,D.inc a,mem_singleton_self _,Subset.rfl,ha,?_⟩
    intro w hw e he _
    rwa [mem_singleton.mp hw] at he
  obtain ⟨A,hA,mx⟩ := exists_max_image bags Finset.card ⟨_,start⟩
  obtain ⟨aa,ba,v,E,inv⟩ := (mem_filter.mp hA).2
  obtain ⟨g,block⟩ := blocked A (.inl ⟨aa,ba⟩)
  obtain ⟨w,wa,e,we,eg,ee,three,all,gone,F,next⟩ := D.advance inv block
  have eq : w = b := by
    by_contra no
    have hi : insert w A ∈ bags :=
      mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem aa,by simp [ba,Ne.symm no],w,F,next⟩
    exact (card_lt_card (ssubset_insert wa)).not_ge (mx _ hi)
  subst w
  obtain ⟨t,bt⟩ := blocked {b} (.inr ⟨mem_singleton_self _,by simpa using ne⟩)
  have single (x : V) (r : R) (h : D.Cross {x} r) : r ∈ D.inc x := by
    obtain ⟨u,hu,_,_,i,_⟩ := h
    rwa [mem_singleton.mp hu] at i
  have tb := (D.label_all {b} t bt (D.inc b) hb (fun r c _ => single b r c)).2
  have right : ∀ r ∈ D.inc b, D.label r = g :=
    fun r hr => (tb r hr).trans ((tb e we).symm.trans eg)
  have av : a = v := by
    by_contra diff
    obtain ⟨y,by'⟩ := blocked {v,b} (.inr ⟨by simp,by simp [ne,diff]⟩)
    have yg : y ≠ g := by
      rintro rfl
      exact gone {v,b} (by simp) (by simp) by'
    have tiny : ((D.inc v) \ E).card ≤ 1 := by
      rw [card_sdiff_of_subset inv.2.1,three]
      have := D.degree v
      omega
    have sub (r : R) (c : D.Cross {v,b} r) (ry : D.label r = y) : r ∈ (D.inc v) \ E := by
      obtain ⟨u,hu,_,_,i,_⟩ := c
      have rg := fun h => yg (ry.symm.trans h)
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_sdiff.mpr ⟨i,fun m => rg (all r m)⟩
      exact (rg (right r i)).elim
    have := (D.label_all {v,b} y by' _ (by exact le_trans tiny (by decide)) sub).1
    omega
  subst v
  have allA := eq_of_subset_of_card_le inv.2.1 (by omega)
  exact ⟨g,allA ▸ all,right⟩
end Board
#print axioms Board.advance
#print axioms Board.common
end TripleGuard
