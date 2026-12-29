import HighClusters

/-! # Peeling a chosen Ore triangle without the density theorem

Follow the edge child down to a five. Its terminal triangle survives every
join on the way up. At each join the restored edge misses the triangle
and its tips, so restoring that edge commutes with peeling the triangle.
-/

namespace BK9.V3
open Finset SimpleGraph LowTriangle
variable {V : Type*} [DecidableEq V] {G F K : SimpleGraph V}
    {S A B T : Finset V} {x y u v : V}

/-- Only the adjacencies on the support matter. In particular either
tip can serve as the name for the identified vertex. -/
theorem FiveOreOn.relabel (o : FiveOreOn G S) (f : V ≃ V) {H : SimpleGraph V}
    (same : ∀ a ∈ S, ∀ b ∈ S, H.Adj (f a) (f b) ↔ G.Adj a b) :
    FiveOreOn H (S.image f) := by
  induction o generalizing H with
  | five size cl =>
    refine .five (by rw [card_image_of_injective _ f.injective, size]) ?_
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    exact (same _ hi _ hk).mpr (cl _ hi _ hk (mt (congrArg f) ne))
  | @join G S F A K B x y j e s left right =>
    have sub : B ⊆ S := j.support.symm ▸ subset_union_right
    have l := left (H := F.comap f.symm) (by simp)
    have r := right (H := K.comap f.symm) (by simp)
    rw [image_insert] at r
    refine .join (x := f x) (y := f y) ?_ l r
    refine ⟨by rw [j.support,image_union],?_,mem_image_of_mem _ j.hx,
      mem_image_of_mem _ j.hy,fun h => j.ne (f.injective h),
      mt (same _ (j.edge_sub j.hx) _ (j.edge_sub j.hy)).mp j.missing,?_,?_,?_,?_,?_,?_,?_⟩
    · refine disjoint_left.mpr ?_
      rintro _ ha hb
      obtain ⟨a,aa,rfl⟩ := mem_image.mp ha
      obtain ⟨b,bb,eq⟩ := mem_image.mp hb
      exact disjoint_left.mp j.disjoint aa (f.injective eq ▸ bb)
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
      simp [same _ (j.edge_sub hi) _ (j.edge_sub hk), j.edge_child _ hi _ hk]
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
      simp [same _ (sub hi) _ (sub hk), j.interior _ hi _ hk]
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      simp [same _ (j.edge_sub j.hx) _ (sub hi),same _ (j.edge_sub j.hy) _ (sub hi),j.split _ hi]
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      rw [same _ (j.edge_sub j.hx) _ (sub hi),same _ (j.edge_sub j.hy) _ (sub hi)]
      exact j.separate _ hi
    · intro a ha b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
      rw [same _ (j.edge_sub hi) _ (sub hk)]
      simpa using j.boundary _ hi _ hk
    · obtain ⟨a,h,e⟩ := j.first
      exact ⟨_,mem_image_of_mem _ h,(same _ (j.edge_sub j.hx) _ (sub h)).mpr e⟩
    · obtain ⟨a,h,e⟩ := j.second
      exact ⟨_,mem_image_of_mem _ h,(same _ (j.edge_sub j.hy) _ (sub h)).mpr e⟩

/-- A certificate for one particular reduction, allowing an arbitrary
ambient graph with the specified remaining edges. -/
def Peel (G : SimpleGraph V) (S T : Finset V) (u v : V) : Prop :=
  ∀ H : SimpleGraph V,
    (∀ i ∈ LowTriangle.rest S T u v, ∀ k ∈ LowTriangle.rest S T u v, H.Adj i k ↔ G.Adj i k) →
    (∀ i ∈ LowTriangle.rest S T u v, H.Adj u i ↔ G.Adj u i ∨ G.Adj v i) →
    FiveOreOn H (insert u (LowTriangle.rest S T u v))

theorem Peel.swap (p : Peel G S T u v) : Peel G S T v u := by
  classical
  intro H inner tips
  rw [show LowTriangle.rest S T v u = LowTriangle.rest S T u v from by unfold LowTriangle.rest; rw [insert_comm]] at *
  let f := Equiv.swap u v
  have fixed (a) (h : a ∈ LowTriangle.rest S T u v) : f a = a := by
    have out := (mem_sdiff.mp h).2
    simp only [mem_insert,not_or] at out
    exact Equiv.swap_apply_of_ne_of_ne out.1 out.2.1
  have id : (LowTriangle.rest S T u v).image f = LowTriangle.rest S T u v := image_congr fixed |>.trans image_id
  have z : f u = v := Equiv.swap_apply_left ..
  have r := p (H.comap f) (by intro i hi k hk; simp [fixed _ hi,fixed _ hk,inner i hi k hk])
    (by intro i hi; simp [z,fixed _ hi,tips i hi,or_comm])
  have a := r.relabel f (H := H) (by intros; rfl)
  rwa [image_insert,id,z] at a

theorem Peel.reduce [DecidableRel G.Adj] (p : Peel G S T u v) (d : LowTriangle G S T u v)
    (h : CriticalOn G S) :
    FiveOreOn (reduced G S T u v) (insert u (LowTriangle.rest S T u v)) :=
  p _ (d.reverse_join h).interior (d.reverse_join h).split

/-- Restore xy before peeling in the edge child, or after peeling in
the parent. The split child is literally unchanged. -/
theorem Peel.lift (p : Peel F A T u v) (j : OreJoin G S F A K B x y)
    (s : FiveOreOn K (insert x B)) (sub : T ⊆ A) (ua : u ∈ A) (va : v ∈ A)
    (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y)
    (xt : x ∉ T) (yt : y ∉ T) : Peel G S T u v := by
  intro H inner tips
  let D := LowTriangle.rest A T u v
  have xd : x ∈ D := mem_sdiff.mpr ⟨j.hx,by simp [Ne.symm ux,Ne.symm vx,xt]⟩
  have yd : y ∈ D := mem_sdiff.mpr ⟨j.hy,by simp [Ne.symm uy,Ne.symm vy,yt]⟩
  have small : D ⊆ A := sdiff_subset
  have inside : D ⊆ LowTriangle.rest S T u v := sdiff_subset_sdiff j.edge_sub (Subset.refl _)
  have off := disjoint_left.mp j.disjoint
  have outside : B ⊆ LowTriangle.rest S T u v := by
    intro i hi
    exact mem_sdiff.mpr ⟨j.support.symm ▸ mem_union_right _ hi,
      fun t => off ((insert_subset ua (insert_subset va sub)) t) hi⟩
  have back (i k : V) : (H ⊔ edge x y).Adj i k ↔
      H.Adj i k ∨ (i = x ∧ k = y) ∨ (i = y ∧ k = x) := by
    rw [sup_adj,edge_adj]
    have := j.ne
    grind
  have left := p (H ⊔ edge x y) (by
    intro i hi k hk
    rw [back,inner i (inside hi) k (inside hk),j.edge_child _ (small hi) _ (small hk)]) (by
    intro i hi
    rw [back,tips i (inside hi),← j.edge_adj ua (small hi) ux uy,← j.edge_adj va (small hi) vx vy]
    simp [ux,uy])
  refine .join (x := x) (y := y) ?_ left s
  refine ⟨?_,disjoint_left.mpr (fun _ hi => off ((insert_subset ua small) hi)),
    mem_insert_of_mem xd,mem_insert_of_mem yd,j.ne,mt (inner x (inside xd) y (inside yd)).mp j.missing,
    fun i _ k _ => back i k,?_,?_,?_,?_,?_,?_⟩
  · rw [j.support]
    ext i
    simp only [LowTriangle.rest,mem_insert,mem_sdiff,mem_union]
    have main (h : i ∈ B) : i ∉ insert u (insert v T) :=
      fun t => off ((insert_subset ua (insert_subset va sub)) t) h
    simp only [mem_insert] at main
    tauto
  · intro i hi k hk
    exact (j.interior _ hi _ hk).trans (inner _ (outside hi) _ (outside hk)).symm
  · intro i hi
    rw [inner _ (inside xd) _ (outside hi),inner _ (inside yd) _ (outside hi),j.split _ hi]
  · intro i hi
    rw [inner _ (inside xd) _ (outside hi),inner _ (inside yd) _ (outside hi)]
    exact j.separate _ hi
  · intro i hi k hk e
    rcases mem_insert.mp hi with rfl|hd
    · rcases (tips _ (outside hk)).mp e with a|a
      · exact j.boundary _ ua _ hk a
      · exact ((j.boundary _ va _ hk a).elim vx vy).elim
    exact j.boundary _ (small hd) _ hk ((inner _ (inside hd) _ (outside hk)).mp e)
  · obtain ⟨i,hi,a⟩ := j.first
    exact ⟨i,hi,(inner _ (inside xd) _ (outside hi)).mpr a⟩
  · obtain ⟨i,hi,a⟩ := j.second
    exact ⟨i,hi,(inner _ (inside yd) _ (outside hi)).mpr a⟩

variable [dec : DecidableRel G.Adj]

/-- The edge descent chooses a terminal triangle together with a
construction of the smaller graph. No extremal bound is needed. -/
theorem FiveOreOn.choose_peel (ore : FiveOreOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) :
    (S.card = 5 ∧ CliqueOn G S) ∨
    ∃ T u v, LowTriangle G S T u v ∧ HighAt G S u ∧ HighAt G S v ∧ Peel G S T u v := by
  classical
  revert dec
  induction ore with
  | five size complete => exact fun _ _ => .inl ⟨size,complete⟩
  | @join G S F A K B x y j e s ih _ =>
    intro dec cap cl
    have zero := zero_budget_iff.mpr cap
    have le := j.budget_monotone e s
    have eq : budget G S = budget F A + budget K (insert x B) := by omega
    obtain ⟨fx,fy,_,_,_,dx,dy⟩ := j.zero_growth e s eq
    have small : budget F A = 0 := by omega
    have inherit {i : V} (hi : HighAt F A i) := j.transfer_high fx fy hi
    have groups : HighClusters F A := by
      intro a b c ha hb hc ne ac bc
      have lift {i k} (hi : HighAt F A i) (hk : HighAt F A k) : G.Adj i k ↔ F.Adj i k :=
        j.edge_adj hi.1 hk.1 (inherit hi).2.1 (inherit hi).2.2
      exact (lift ha hb).mp (cl _ _ _ (inherit ha).1 (inherit hb).1 (inherit hc).1 ne
        ((lift ha hc).mpr ac) ((lift hb hc).mpr bc))
    right
    rcases ih (zero_budget_iff.mp small) groups with ⟨size,complete⟩ | ⟨T,u,v,d,hu,hv,p⟩
    · let T := (A.erase x).erase y
      have sizeT : T.card = 3 := by
        unfold T
        rw [card_erase_of_mem (mem_erase.mpr ⟨j.ne.symm,j.hy⟩),card_erase_of_mem j.hx,size]
      have data {w : V} (hw : w ∈ T) : w ∈ A ∧ w ≠ x ∧ w ≠ y := by
        obtain ⟨ny,h⟩ := mem_erase.mp hw
        exact ⟨(mem_erase.mp h).2,(mem_erase.mp h).1,ny⟩
      have adj {w z : V} (hw : w ∈ T) (hz : z ∈ A) (ne : w ≠ z) : G.Adj w z := by
        obtain ⟨wa,wx,wy⟩ := data hw
        exact (j.edge_adj wa hz wx wy).mpr (complete _ wa _ hz ne)
      refine ⟨T,x,y,⟨sizeT,?_,fun _ hw _ hz n => adj hw (data hz).1 n,
        j.edge_sub j.hx,j.edge_sub j.hy,j.ne,j.missing,
        fun _ hw => (adj hw j.hx (data hw).2.1).symm,
        fun _ hw => (adj hw j.hy (data hw).2.2).symm⟩,
        ⟨j.edge_sub j.hx,dx⟩,⟨j.edge_sub j.hy,dy⟩,?_⟩
      · intro w hw
        obtain ⟨wa,wx,wy⟩ := data hw
        refine mem_filter.mpr ⟨j.edge_sub wa,?_⟩
        rw [j.deg_edge_interior wa wx wy]
        have := complete.degIn_add_one wa
        omega
      · intro H inner tips
        have id : LowTriangle.rest S T x y = B := by
          have ab : insert x (insert y T) = A := by
            unfold T
            rw [insert_erase (mem_erase.mpr ⟨j.ne.symm,j.hy⟩),insert_erase j.hx]
          unfold LowTriangle.rest
          rw [ab,j.support]
          ext a
          simp only [mem_sdiff,mem_union]
          have : a ∈ A → a ∉ B := fun h => disjoint_left.mp j.disjoint h
          tauto
        rw [id] at inner tips ⊢
        suffices FiveOreOn H ((insert x B).image (Equiv.refl V)) by simpa using this
        apply s.relabel
        intro i hi k hk
        rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hk with rfl|hk'
        · simp
        · exact (tips k hk').trans (j.split k hk').symm
        · rw [H.adj_comm, K.adj_comm]
          exact (tips i hi').trans (j.split i hi').symm
        · exact (inner i hi' k hk').trans (j.interior i hi' k hk').symm
    obtain ⟨uh,ux,uy⟩ := inherit hu
    obtain ⟨vh,vx,vy⟩ := inherit hv
    have miss := mt (j.edge_adj d.hx d.hy ux uy).mp d.missing
    have xt : x ∉ T := fun h => miss (cl _ _ _ uh vh ⟨j.edge_sub j.hx,dx⟩ d.ne
      ((j.edge_adj d.hx j.hx ux uy).mpr (d.first _ h))
      ((j.edge_adj d.hy j.hx vx vy).mpr (d.second _ h)))
    have yt := mt (j.restored_both d fx fy hu.2 hv.2).mpr xt
    have sub : T ⊆ A := d.low.trans (filter_subset ..)
    have safe {w} (hw : w ∈ T) : w ≠ x ∧ w ≠ y :=
      ⟨fun eq => xt (eq ▸ hw),fun eq => yt (eq ▸ hw)⟩
    refine ⟨T,u,v,⟨d.size,?_,?_,uh.1,vh.1,d.ne,miss,?_,?_⟩,uh,vh,
      p.lift j s sub d.hx d.hy ux uy vx vy xt yt⟩
    · intro w hw
      exact mem_filter.mpr ⟨j.edge_sub (sub hw),
        (j.deg_edge_interior (sub hw) (safe hw).1 (safe hw).2).trans (mem_filter.mp (d.low hw)).2⟩
    · intro w hw z hz ne
      exact (j.edge_adj (sub hw) (sub hz) (safe hw).1 (safe hw).2).mpr (d.clique _ hw _ hz ne)
    · exact fun _ hw => (j.edge_adj d.hx (sub hw) ux uy).mpr (d.first _ hw)
    · exact fun _ hw => (j.edge_adj d.hy (sub hw) vx vy).mpr (d.second _ hw)

theorem FiveOreOn.peel_splits {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (ore : FiveOreOn G S) (h : CriticalOn G S)
    (cap : ∀ v ∈ S, degIn G S v ≤ 5) (cl : HighClusters G S) : LowSplitOn G S := by
  classical
  rcases ore.choose_peel cap cl with ⟨size,c⟩ | ⟨T,u,v,d,_,_,p⟩
  · exact .five size c
  · exact .split d h cap ((p.reduce d h).peel_splits (d.critical h)
      (d.cap h cap) (d.cluster_reduce h cap cl))
termination_by S.card
decreasing_by
  have := d.size_reduction h
  omega

#print axioms FiveOreOn.peel_splits

end BK9.V3
