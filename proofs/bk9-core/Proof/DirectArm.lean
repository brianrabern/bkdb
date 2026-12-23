import DirectApart

/-! # XIV §4. Transfer a basic pair plus either kind of second repeat. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A R D : Finset V} {q y s v a u : V} {f : Frame G A q y}
    {c : V → ℕ} {d : Finset V → ℕ} {W : Finset (Finset V)} {j : Bool}

structure Double (f : Frame G A q y) (j : Bool) (s v a u : V) : Prop where
  hs : s ∈ A
  hv : v ∈ f.B
  sv : ¬ G.Adj s v
  au : ¬ G.Adj a u
  dis : Disjoint ({s,v} : Finset V) {a,u}
  fork : (j = true ∧ a ∈ A ∧ u ∈ f.B) ∨
    (j = false ∧ a ∈ f.E q ∧ u ∈ A ∪ f.B ∧ ¬ G.Adj s a ∧ ¬ G.Adj v a)

abbrev pairs (s v a u : V) : Finset (Finset V) := {{s,v},{a,u}}

omit [DecidableEq V] [Fintype V] in
theorem Free.legal (fr : Free G R W c d) (i : D ∈ W) (k : a ∈ D) :
    d D ∉ seen G c R a := by
  intro h
  obtain ⟨y,l,e,eq⟩ := mem_seen.mp h
  exact (fr _ i).2 _ k _ l e eq.symm

theorem Saved.arm_exact (m : Minimum G) (g : Saved G R c s v a u)
    (hs : s ∈ A) (hv : v ∈ f.B) (ha : a ∈ f.E q) (hu : u ∈ A ∪ f.B) :
    ∃ X ⊆ ({u} : Finset V), Good G c (R ∪ {s,v,a} ∪ X) ∧ Armed f (R ∪ {s,v,a} ∪ X) c ∧
      (u ∈ X → c a = c u) := by
  rcases g.second with h|⟨h,k⟩
  · refine ⟨∅,empty_subset _,by simpa using g.good,?_,by simp⟩
    intro H d sub old hc dis yi
    rw [f.split,Extends,union_insert,insert_eq_of_mem (mem_union_left _ yi)]
    exact f.finish_repeat m hc dis hs hv (sub (by simp)) (sub (by simp))
      (by rw [old s (by simp),old v (by simp),g.first]) ha (sub (by simp)) (mem_union_left _ hs)
      (sub (by simp)) (by rw [old a (by simp),old s (by simp),h])
  refine ⟨{u},Subset.refl _,by rw [union_singleton]; exact k,?_,fun _ => h⟩
  intro H d sub old hc dis yi
  rw [f.split,Extends,union_insert,insert_eq_of_mem (mem_union_left _ yi)]
  exact f.finish_repeat m hc dis hs hv (sub (by simp)) (sub (by simp))
    (by rw [old s (by simp),old v (by simp),g.first]) ha (sub (by simp)) hu
    (sub (by simp)) (by rw [old a (by simp),old u (by simp),h])

namespace Double
variable (b : Double f j s v a u)
include b

omit [Fintype V] [DecidableRel G.Adj] in
theorem batch : Batch (pairs s v a u) := by
  have sv : s ≠ v := fun e => disjoint_left.mp f.separate b.hs (e.symm ▸ b.hv)
  have au : a ≠ u := by
    rcases b.fork with ⟨_,i,k⟩|⟨_,i,k,_⟩
    · exact fun e => disjoint_left.mp f.separate i (e.symm ▸ k)
    exact fun e => (f.ext _ f.tip _ i).2 (mem_insert_of_mem (mem_union_right _ (e.symm ▸ k)))
  refine ⟨⟨_,mem_insert_self ..⟩,card_le_two,?_,?_⟩
  · intro X i
    simp only [pairs,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl
    · exact card_pair sv
    · exact card_pair au
  intro X i Y k n
  simp only [pairs,mem_insert,mem_singleton] at i k
  rcases i with rfl|rfl <;> rcases k with rfl|rfl <;> first | contradiction | exact b.dis | exact b.dis.symm

theorem apply_colours (m : Minimum G) (hc : Good G c R) (off : Disjoint R {s,v,a,u})
    (free : Free G R (pairs s v a u) c d)
    (ne : j = true → d {s,v} ≠ d {a,u}) :
    ∃ H : Finset V, ∃ h, R ⊆ H ∧ H ⊆ R ∪ {s,v,a,u} ∧ a ∈ H ∧
      (∀ x ∈ R, h x = c x) ∧ Good G h H ∧ Armed f H h ∧ Writes R H (pairs s v a u) h d := by
  have i : ({s,v} : Finset V) ∈ pairs s v a u := mem_insert_self ..
  have k : ({a,u} : Finset V) ∈ pairs s v a u := by simp [pairs]
  have sv : s ≠ v := fun e => disjoint_left.mp f.separate b.hs (e.symm ▸ b.hv)
  have so : s ∉ R := disjoint_right.mp off (by simp)
  have vo : v ∉ R := disjoint_right.mp off (by simp)
  have ao : a ∉ R := disjoint_right.mp off (by simp)
  have uo : u ∉ R := disjoint_right.mp off (by simp)
  have eq : R ∪ {s,v,a,u} = R ∪ {s,v} ∪ {a,u} := by ext; simp; tauto
  have write (h : V → ℕ) (hs : h s = d {s,v}) (hv : h v = d {s,v}) (ha : h a = d {a,u})
      (X : Finset V) (sub : X ⊆ R ∪ {s,v,a,u}) (hu : u ∈ X → h u = d {a,u}) :
      Writes R X (pairs s v a u) h d := by
    intro x l n
    have j := (mem_union.mp (sub l)).resolve_left n
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl|rfl|rfl
    · exact ⟨_,i,by simp,hs⟩
    · exact ⟨_,i,by simp,hv⟩
    · exact ⟨_,k,by simp,ha⟩
    exact ⟨_,k,by simp,hu l⟩
  rcases b.fork with ⟨on,ai,ui⟩|⟨_,ai,ui,sa,va⟩
  · obtain ⟨g,old,good,gs,gv⟩ := colour_pair hc so vo sv b.sv (free _ i).1
      (free.legal i (by simp)) (free.legal i (by simp))
    have dj := disjoint_union_left.mpr ⟨off.mono_right (by
      intro x h
      simp only [mem_insert,mem_singleton] at h ⊢; tauto),b.dis⟩
    have skip (x) (l : x ∈ ({a,u} : Finset V)) : d {a,u} ∉ seen G g (R ∪ {s,v}) x := by
      intro bad
      obtain ⟨z,h,e,zx⟩ := mem_seen.mp bad
      rcases mem_union.mp h with p|p
      · exact (free _ k).2 x l z p e ((old z p).symm.trans zx).symm
      simp only [mem_insert,mem_singleton] at p
      rcases p with rfl|rfl
      · exact ne on (gs.symm.trans zx)
      · exact ne on (gv.symm.trans zx)
    obtain ⟨w,stay,ok,wa,wu⟩ := colour_pair good (disjoint_right.mp dj (by simp))
      (disjoint_right.mp dj (by simp)) (fun e : a = u => disjoint_left.mp f.separate ai (e.symm ▸ ui))
      b.au (free _ k).1 (skip _ (by simp)) (skip _ (by simp))
    have ws := (stay s (by simp)).trans gs
    have wv := (stay v (by simp)).trans gv
    rw [← eq] at ok
    exact ⟨_,w,subset_union_left,Subset.refl _,by simp,
      fun _ h => (stay _ (mem_union_left _ h)).trans (old _ h),ok,
      two_cross m b.hs b.hv ai ui
        (fun e => disjoint_left.mp b.dis (by simp) (by simp [e] : v ∈ ({a,u} : Finset V)))
        subset_union_right (ws.trans wv.symm) (wa.trans wu.symm),
      write _ ws wv wa _ (Subset.refl _) (fun _ => wu)⟩
  have au : a ≠ u := fun e => disjoint_right.mp f.dis_wing
    (f.ext_base f.tip ai) (e.symm ▸ ui)
  obtain ⟨h,old,g,hs,ha⟩ := transfer hc so vo ao uo sv au b.dis b.sv b.au sa va
    (free _ i).1 (free _ k).1 (free.legal i (by simp)) (free.legal i (by simp))
    (free.legal k (by simp)) (free.legal k (by simp))
  obtain ⟨X,xu,good,arm,present⟩ := g.arm_exact m b.hs b.hv ai ui
  have sub : R ∪ {s,v,a} ∪ X ⊆ R ∪ {s,v,a,u} := by
    intro x l
    rcases mem_union.mp l with p|p
    · simp only [mem_union,mem_insert,mem_singleton] at p ⊢; tauto
    simp [mem_singleton.mp (xu p)]
  refine ⟨_,h,subset_union_left.trans subset_union_left,sub,by simp,old,good,arm,
    write _ hs (g.first.symm.trans hs) ha _ sub ?_⟩
  intro l
  have un : u ∉ ({s,v} : Finset V) := disjoint_right.mp b.dis (by simp)
  have ux : u ∈ X := by
    simp only [mem_union,mem_insert,mem_singleton] at l un
    tauto
  exact (present ux).symm.trans ha

end Double
end BK9.V3.Direct
