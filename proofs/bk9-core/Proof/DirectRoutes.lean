import DirectStage

/-! # XIV §4. Two restoration orders for doubles against a basic repeat. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R D : Finset V} {q y p z a b x : V} {f : Frame G A q y} {g : Frame G B p z}
    {c : V → ℕ} {free : Prop}

theorem Initial.finish {k : g.Basic} (r : Initial g k R c) (m : Minimum G) (hc : Good G c R)
    (i : b ∈ g.E p) (bo : b ∉ R) : Extends G c R g.block := by
  obtain ⟨d,keep,ok⟩ := g.restore_y m hc k.hs
    (fun _ j n l => (g.keep k.hs k.hv).2 _ j n (r.1 l))
  have bz : b ≠ z := fun e => g.off_y (e ▸ g.ext_base g.tip i)
  obtain ⟨e,stay,h⟩ := g.finish_blank m ok
    (disjoint_insert_right.mpr ⟨g.yT,(g.keep k.hs k.hv).1.mono_right r.1⟩)
    k.hs k.hv (mem_insert_of_mem (r.2.1 k.smem)) (mem_insert_of_mem (r.2.1 k.vmem))
    (by rw [keep _ (r.2.1 k.smem),keep _ (r.2.1 k.vmem),r.2.2]) i (by simp [bo,bz])
  refine ⟨e,fun _ j => (stay _ (mem_insert_of_mem j)).trans (keep _ j),?_⟩
  rw [g.split,union_insert,← insert_union]
  exact h

theorem last_twin (m : Minimum G) (t : f.Twin) (hc : Good G c R)
    (win : Armed f R c) (dis : Disjoint f.T R) (yi : y ∈ R)
    (all : f.base ⊆ R ∪ f.E q) : False := by
  obtain ⟨d,old,good⟩ := greedy_set m hc dis f.centre.size (U := f.E q) (fun _ i => t.hit i)
  have dj : Disjoint f.T (f.E q) :=
    disjoint_left.mpr fun _ i j => (t.hit j _ i).ne rfl
  exact finish_all m good (win.next subset_union_left old)
    (disjoint_union_right.mpr ⟨dis,dj⟩) (mem_union_left _ yi) all

theorem route_shared (m : Minimum G) (t : f.Twin) (dis : Disjoint f.block g.block)
    (start : Prepared f g D free) (left : D ⊆ f.E q) (i : b ∈ D) (j : b ∈ g.E p)
    (cross : G.Adj y p ∨ G.Adj y z) : False := by
  obtain ⟨R,c,k⟩ := start
  obtain ⟨u,ui,uo⟩ := k.spare
  obtain ⟨a,r⟩ := k.other
  obtain ⟨v,vo,ev,vb⟩ : ∃ v ∉ R, G.Adj y v ∧ v ∈ g.block := by
    rcases cross with h|h
    · exact ⟨p,disjoint_left.mp ((g.keep a.hs a.hv).1.mono_right r.1) g.tip,h,g.middle g.tip⟩
    · exact ⟨z,fun i => (mem_union.mp (r.1 i)).elim g.off_y a.noy,h,g.tip_y⟩
  have ne : u ≠ v := fun e => disjoint_left.mp dis (f.tri ui) (e.symm ▸ vb)
  obtain ⟨d,old,ok⟩ := restore_one m k.good uo vo ne (f.touch u ui) ev
  have next := r.next (subset_insert ..) old (insert_subset (mem_union_right _ f.tip_y)
    subset_union_left) dis.symm
  obtain ⟨h,keep,hc⟩ := next.finish m ok j
    (fun l => f.off_y (((mem_insert.mp l).resolve_right (disjoint_left.mp k.blank i)) ▸
       f.ext_base f.tip (left i)))
  have sub : R ⊆ insert y R ∪ g.block := (subset_insert ..).trans subset_union_left
  apply last_twin m t hc (k.arm.next sub (fun _ l =>
    (keep _ (mem_insert_of_mem l)).trans (old _ l)))
    (disjoint_union_right.mpr ⟨disjoint_insert_right.mpr ⟨f.yT,k.dis⟩,dis.mono_left f.middle⟩)
    (mem_union_left _ (mem_insert_self ..))
  intro a ai
  by_cases u : a ∈ g.block
  · exact mem_union_left _ (mem_union_right _ u)
  by_cases l : a ∈ D
  · exact mem_union_right _ (left l)
  exact mem_union_left _ (sub (k.old (mem_sdiff.mpr ⟨mem_inter.mpr
    ⟨ai,mem_sdiff.mpr ⟨mem_univ _,u⟩⟩,l⟩)))

theorem route_distinct (m : Minimum G) (t : f.Twin) (dis : Disjoint f.block g.block)
    (start : Prepared f g {x,b} True) (ex : x ∈ g.E p) (ox : x ∈ f.base)
    (xy : G.Adj x y) (ey : y ∈ g.E p) (eb : b ∈ f.E q) : False := by
  obtain ⟨R,c,k⟩ := start
  obtain ⟨a,r⟩ := k.other
  obtain ⟨u,hu,uo,v,hv,vo,ne⟩ := k.bonus trivial
  have po := disjoint_left.mp ((g.keep a.hs a.hv).1.mono_right r.1) g.tip
  have yo := k.yout
  have py : p ≠ y := fun e => disjoint_left.mp dis f.tip_y (e ▸ g.middle g.tip)
  obtain ⟨d,old,ok⟩ := restore_one m k.good po yo py (g.ext _ g.tip _ ex).1.symm xy
  have next : Initial g a (insert x R) d := by
    refine ⟨insert_subset (mem_union_left _ (g.ext_base g.tip ex)) r.1,
      r.2.1.trans (subset_insert ..),?_⟩
    rw [old _ (r.2.1 a.smem),old _ (r.2.1 a.vmem),r.2.2]
  obtain ⟨h,keep,hc⟩ := next.finish m ok ey (by simp [yo,xy.ne.symm])
  have sub : R ⊆ insert x R ∪ g.block := (subset_insert ..).trans subset_union_left
  have off (w) (i : w ∈ A) (j : w ∉ R) : w ∉ insert x R ∪ g.block := by
    intro l
    have wx := (mem_insert.mp ((mem_union.mp l).resolve_right
      (disjoint_left.mp dis (f.tri i)))).resolve_right j
    exact disjoint_left.mp f.dis_wing (mem_union_left _ i) (wx.symm ▸ ox)
  obtain ⟨w,stay,good⟩ := restore_one m hc (off _ hu uo) (off _ hv vo) ne (f.touch _ hu) (f.touch _ hv)
  apply last_twin m t good (k.arm.next (sub.trans (subset_insert ..)) (fun _ l =>
    (stay _ (sub l)).trans ((keep _ (mem_insert_of_mem l)).trans (old _ l))))
    (disjoint_insert_right.mpr ⟨f.yT,disjoint_union_right.mpr
      ⟨disjoint_insert_right.mpr ⟨disjoint_right.mp f.dis_base ox,k.dis⟩,dis.mono_left f.middle⟩⟩)
    (mem_insert_self ..)
  intro r i
  by_cases rb : r = b
  · exact mem_union_right _ (rb.symm ▸ eb)
  by_cases rg : r ∈ g.block
  · exact mem_union_left _ (mem_insert_of_mem (mem_union_right _ rg))
  by_cases rx : r = x
  · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert.mpr (.inl rx))))
  exact mem_union_left _ (mem_insert_of_mem (sub (k.old (mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,rg⟩⟩,by simp [rb,rx]⟩))))

end BK9.V3.Direct
