import TriBalance

/-! Every low start can reach a fourth departure or a genuine wall.
There are no restrictions on repeated contacts in this theorem. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}


theorem enter (bad : ¬G.Colorable 4) (T : Triple G Q) (cap : Cap G)
    (h : Hole G g x) (out : x ∉ Q) (m : i ∈ Q) (e : G.Adj x i) :
    Hole G (update g x (g i)) i ∧ x ∈ donors G Q (update g x (g i)) i i := by
  have s := lowSlide bad h (T.low cap ⟨out,i,m,e.symm⟩) e
  refine ⟨s.slide h,donor_iff.mpr ⟨out,_,.start,e.symm,?_⟩⟩
  intro y a eq
  by_contra d
  rw [update_self,update_of_ne d] at eq
  exact h _ e.ne.symm _ d a eq.symm

theorem allThin (bad : ¬G.Colorable 4) (T : Triple G Q) (cap : Cap G)
    (h : Hole G g x) (out : x ∉ Q)
    (small : ∀ i ∈ Q, G.Adj x i → Thin G Q (update g x (g i)) i) :
    Single G Q x ∨ Wall G Q g x := by
  by_cases hit : ∃ i ∈ Q, G.Adj x i
  case neg => exact .inl fun i mi _ _ e => (hit ⟨i,mi,e.symm⟩).elim
  obtain ⟨i,m,e⟩ := hit
  obtain ⟨o,a⟩ := enter bad T cap h out m e
  rcases (small _ m e).singleOrAll bad T m o cap m a with s|c
  · exact .inl s
  have no (y) (ny : y ∉ Q) (d : y ≠ x) (u) (mu : u ∈ Q) (j : G.Adj u y)
      (w) (mw : w ∈ Q) : g w ≠ g y := by
    obtain ⟨v,l,k⟩ := exists_mem_notMem_of_card_lt_card
      (show #({w} : Finset V) < #Q by rw [card_singleton,T.size]; decide)
    have nw : w ≠ v := fun r => k (mem_singleton.mpr r.symm)
    have wx : w ≠ x := by rintro rfl; contradiction
    have t := (small _ l (c.2 _ l).symm).outside mu ny j
    simpa only [update_of_ne wx,update_of_ne d] using spare_iff.mp t w mw nw
  obtain ⟨d,_,missing⟩ := exists_mem_notMem_of_card_lt_card
    (show #(Q.image g) < #(univ : Finset C) by
      rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt (by rw [T.size]; decide))
  have inj : Set.InjOn g ↑Q := fun a ma b mb eq =>
    by_contra fun n => h _ (by rintro rfl; contradiction) _ (by rintro rfl; contradiction)
      (T.clique ma mb n) eq
  have eq : insert d (Q.image g) = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_insert_of_notMem missing,card_image_iff.mpr inj,T.size,card_univ,Fintype.card_fin])
  right
  refine ⟨c,d,fun _ l r => missing (mem_image.mpr ⟨_,l,r⟩),?_⟩
  intro u mu y ny yx j
  have l : g y ∈ insert d (Q.image g) := eq.symm ▸ mem_univ _
  rcases mem_insert.mp l with p|p
  · exact p
  obtain ⟨w,mw,z⟩ := mem_image.mp p
  exact (no y ny yx u mu j w mw z).elim

/-- No assumption of single contact. The conclusion applies to every
initial coloring with one low blank. The fourth departure counts the
return, and counts incidences, which can share a low endpoint. -/
theorem escape (K : Crit G 4 univ) (free : G.CliqueFree 5) (cap : Cap G)
    (cov : ∀ i, G.degree i = 5 → ∃ Q, i ∈ Q ∧ Triple G Q)
    (lo : G.degree r ≤ 4) (h : Hole G f r) :
    ∃ g x, Slides G f r g x ∧ Hole G g x ∧ G.degree x ≤ 4 ∧
      ∃ Q, Triple G Q ∧ (Wall G Q g x ∨
        ∃ i ∈ Q, G.Adj x i ∧ 4 ≤ ways G Q (update g x (g i)) i) := by
  have bad : ¬G.Colorable 4 := fun c => K.1 ((colOn_univ_iff G 4).mpr c)
  by_contra no
  have small (Q) (T : Triple G Q) (i) (m : i ∈ Q) {g x} (p : Slides G f r g x)
      (out : x ∉ Q) (e : G.Adj x i) : Thin G Q (update g x (g i)) i := by
    have l := T.low cap ⟨out,i,m,e.symm⟩
    have a := (enter bad T cap (p.valid h) out m e).1
    exact by_contra fun n => no ⟨g,x,p,p.valid h,l,Q,T,.inr ⟨i,m,e,(ninth bad T m a).mpr n⟩⟩
  apply Search.impossible (G := G) (f := f) (r := r) _ K free (fun Q T => small Q T)
  refine ⟨bad,cap,cov,?_,h,lo⟩
  intro Q T g x p out
  apply (allThin bad T cap (p.valid h) out (fun i m => small Q T i m p out)).resolve_right
  intro w
  exact no ⟨g,x,p,p.valid h,T.low cap (w.1.touch T.ne),Q,T,.inl w⟩

theorem threeNew (K : Crit G 4 univ) (free : G.CliqueFree 5) (cap : Cap G)
    (cov : ∀ i, G.degree i = 5 → ∃ Q, i ∈ Q ∧ Triple G Q)
    (single : ∀ Q, Triple G Q → ∀ x ∉ Q, Single G Q x)
    (lo : G.degree r ≤ 4) (h : Hole G f r) :
    ∃ g x, Slides G f r g x ∧ Hole G g x ∧ G.degree x ≤ 4 ∧
      ∃ Q, Triple G Q ∧ ∃ i ∈ Q, G.Adj x i ∧
      ∃ S : Finset V, 3 ≤ #S ∧ x ∉ S ∧ ∀ y ∈ S, Touch G Q y ∧
        ∃ w, Slides G f r w y ∧ Hole G w y ∧ w x = g i ∧
          ∀ z ∉ Q, z ≠ x → w z = g z := by
  have bad : ¬G.Colorable 4 := fun c => K.1 ((colOn_univ_iff G 4).mpr c)
  obtain ⟨g,x,p,o,l,Q,T,w|⟨i,m,e,big⟩⟩ := escape K free cap cov lo h
  · have le : #Q ≤ 1 := card_le_one.mpr fun a ma b mb =>
      single _ T x w.1.1 a ma b mb (w.1.2 a ma) (w.1.2 b mb)
    rw [T.size] at le
    omega
  let w := update g x (g i)
  have init : Slides G f r w i := p.step (lowSlide bad o l e)
  let P := ports G Q w i
  let D := donors G Q w i
  have dis : (↑P : Set V).PairwiseDisjoint D := by
    intro u a v b d
    exact Finset.disjoint_left.mpr fun y s t =>
      d (single Q T y (donor_iff.mp s).1 _ (mem_filter.mp a).1
        _ (mem_filter.mp b).1 (exits s) (exits t))
  have more : 4 ≤ #(P.biUnion D) := by rw [card_biUnion dis]; exact big
  have out := T.off l
  have mx : x ∈ P.biUnion D := mem_biUnion.mpr ⟨i,entered m,(enter bad T cap o out m e).2⟩
  refine ⟨g,x,p,o,l,Q,T,i,m,e,(P.biUnion D).erase x,?_,by simp,?_⟩
  · rw [card_erase_of_mem mx]; omega
  intro y a
  obtain ⟨u,k,s⟩ := mem_biUnion.mp (mem_erase.mp a).2
  have t : Touch G Q y := ⟨(donor_iff.mp s).1,u,(mem_filter.mp k).1,exits s⟩
  obtain ⟨_,v,run,donor⟩ := donor_iff.mp s
  have follow {v a} (q : Turn G Q w i v a) : Slides G f r v a := by
    induction q with
    | start => exact init
    | pivot _ _ step ih => exact ih.step step
  have endp := (follow run).step donor
  have same := (run.good m (init.valid h)).2.2.1
  have keep (z) (nz : z ∉ Q) : update v u (v y) z = w z := by
    have ne : z ≠ u := fun d => nz (d.symm ▸ (mem_filter.mp k).1)
    rw [update_of_ne ne,same z nz]
  refine ⟨t,_,endp,endp.valid h,?_,fun z nz ne => ?_⟩
  · rw [keep x out]; exact update_self ..
  rw [keep z nz]; exact update_of_ne ne ..

end Reopen.Door.Clear.Tri
