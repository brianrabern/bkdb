import DirectArm

/-! # XIV §4. One basic and one doubled prescription on separate displays. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B R D : Finset V} {q y p z a b s v u : V} {f : Frame G A q y} {g : Frame G B p z}
    {j : Bool}

omit [Fintype V] in
theorem rows_pairs (s v a u : V) : rows (pairs s v a u) = {s,v,a,u} := by
  ext; simp [rows,pairs]; tauto

structure Cost (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (j : Bool) (s v : V) :
    Prop where
  one : degIn G R s ≤ 5
  two : degIn G R v ≤ 5
  sum : degIn G R s + degIn G R v + j.toNat ≤ 9

omit [DecidableEq V] [Fintype V] in
theorem Cost.mono (k : Cost G D j s v) (sub : R ⊆ D) : Cost G R j s v :=
  ⟨(degIn_mono sub _).trans k.one,(degIn_mono sub _).trans k.two,
   (Nat.add_le_add_right (Nat.add_le_add (degIn_mono sub _) (degIn_mono sub _)) _).trans k.sum⟩

omit [Fintype V] in
theorem double_bounds (c : Cost G R j s v) (d : Cost G R j a u) :
    FitsFive G R (pairs s v a u) ∧
      ∀ X ∈ pairs s v a u, (nb G R X).card + j.toNat ≤ 9 := by
  constructor
  · intro X i x k
    simp only [pairs,mem_insert,mem_singleton] at i
    rcases i with rfl|rfl <;> simp only [mem_insert,mem_singleton] at k
    · rcases k with rfl|rfl
      · exact c.one
      · exact c.two
    · rcases k with rfl|rfl
      · exact d.one
      · exact d.two
  intro X i
  simp only [pairs,mem_insert,mem_singleton] at i
  rcases i with rfl|rfl
  · exact (Nat.add_le_add_right nb_pair_le _).trans c.sum
  exact (Nat.add_le_add_right nb_pair_le _).trans d.sum

theorem Double.run (k : Double f j s v a u) (m : Minimum G)
    (sub : R ⊆ outer f g)
    (off : Disjoint R {s,v,a,u}) (apart : Disjoint g.block {s,v,a,u})
    (c : Cost G (R ∪ (B ∪ g.B)) j s v)
    (d : Cost G (R ∪ (B ∪ g.B)) j a u)
    (safe : Secure G R (pairs s v a u) j) :
    ∃ H : Finset V, ∃ h, R ⊆ H ∧ H ⊆ R ∪ (B ∪ g.B) ∪ {s,v,a,u} ∧ a ∈ H ∧
      Good G h H ∧ Armed f H h ∧ ∃ b : g.Basic, Initial g b H h := by
  obtain ⟨x,i,w,l,e⟩ := g.basic
  let b : g.Basic := ⟨x,w,i,l,e⟩
  let U : Finset (Finset V) := {b.pair}
  let W := pairs s v a u
  have ru : rows U = b.pair := by simp [U,rows]
  have rw' : rows W = {s,v,a,u} := rows_pairs ..
  have su : Batch U := singleton_batch b.ne
  have dr : Disjoint R (rows U) := by
    rw [ru]
    exact (disjoint_sdiff.symm.mono_left (sub.trans inter_subset_right)).mono_right b.sub
  have dw : Disjoint R (rows W) := by rw [rw']; exact off
  have dj : Disjoint (rows U) (rows W) := by rw [ru,rw']; exact apart.mono_left b.sub
  have rb : R ∪ rows W ⊆ g.base := union_subset (sub.trans inter_subset_right)
    (by rw [rw']; exact fun _ i => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp apart i⟩)
  have ca := g.left_cost m b.hs rb
  have cb := g.right_cost m b.hv rb
  have le : R ∪ rows U ⊆ R ∪ (B ∪ g.B) := by rw [ru]; exact union_subset_union (Subset.refl _) b.wings
  have fit : FitsFive G R U := by
    intro X i z h
    rw [mem_singleton.mp i] at h
    rcases mem_insert.mp h with rfl|h
    · exact (degIn_mono subset_union_left _).trans (ca.trans (by decide))
    rw [mem_singleton.mp h]
    exact (degIn_mono subset_union_left _).trans cb
  have lc (X) (i : X ∈ U) : (nb G (R ∪ rows W) X).card ≤ 9 := by
    rw [mem_singleton.mp i]
    exact (nb_pair_le (x := b.s) (y := b.v)).trans (by omega)
  have rc := (double_bounds (c.mono le) (d.mono le)).2
  have fit' := (double_bounds (c.mono subset_union_left) (d.mono subset_union_left)).1
  obtain ⟨r,t,hc,free,next,dist⟩ := su.colour m k.batch dj dr dw lc rc fit fit' safe
  rw [ru] at dr dj
  obtain ⟨h,old,gh,eq,write⟩ := Free.pair free hc (disjoint_right.mp dr b.smem)
    (disjoint_right.mp dr b.vmem) b.ne b.miss
  rw [rw'] at dj
  have eq' : ({s,v} : Finset V) ≠ {a,u} := fun e =>
    disjoint_left.mp k.dis (mem_insert_self ..) (by rw [← e]; simp)
  obtain ⟨H,r',lo,hi,ai,keep,good,arm,_⟩ := k.apply_colours m gh (disjoint_union_left.mpr ⟨off,dj⟩)
    (next _ _ old write) (fun on => dist on _ (mem_insert_self ..) _ (by simp [pairs]) eq')
  refine ⟨_,_,subset_union_left.trans lo,hi.trans (union_subset_union
    (union_subset_union (Subset.refl _) b.wings) (Subset.refl _)),ai,good,arm,
    b,?_,subset_union_right.trans lo,?_⟩
  · exact hi.trans (union_subset (union_subset (sub.trans (inter_subset_right.trans
      subset_union_left)) subset_union_right)
      (fun _ i => mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp apart i⟩)))
  rw [keep _ (mem_union_right _ b.smem),keep _ (mem_union_right _ b.vmem)]
  exact eq

end BK9.V3.Direct
