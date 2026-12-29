import RootedCut

/-! # Simultaneous cuts for the different replacements of one high -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {P : Policy V} {r s : Sides V}
    {b : Bool} {x y w : V} {A M W Q D U : Finset V} {K : Holds V}

/-- Every component of B touches q. -/
def AttachedTo (G : SimpleGraph V) (q : V) (B : Finset V) :=
  ∀ Z ⊆ B, Z.Nonempty → ∃ z ∈ Z, G.Adj q z ∨ ∃ u ∈ B \ Z, G.Adj z u

variable {B : V → Finset V}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem combine (mark : Marked G M {w,y} x)
    (attach : ∀ q ∈ Q, AttachedTo G q (B q))
    (miss : ∀ q ∈ Q, ∀ z ∈ B q, ¬ G.Adj y z) :
    Guarded G (M ∪ Q.biUnion B) {w,y} (insert x Q) := by
  intro Z sub pos
  by_cases h : (M ∩ Z).Nonempty
  · obtain ⟨z,zs,k⟩ := mark _ inter_subset_left h
    obtain ⟨zm,zz⟩ := mem_inter.mp zs
    refine ⟨z,zz,?_⟩
    rcases k with ⟨e,i⟩|⟨u,uh,zu⟩
    · exact .inl ⟨⟨x,mem_insert_self ..,e⟩,i⟩
    obtain ⟨um,out⟩ := mem_sdiff.mp uh
    exact .inr ⟨u,mem_sdiff.mpr ⟨mem_union_left _ um,
      fun uz => out (mem_inter.mpr ⟨um,uz⟩)⟩,zu⟩
  obtain ⟨i,iz⟩ := pos
  obtain ⟨q,hq,iq⟩ := mem_biUnion.mp ((mem_union.mp (sub iz)).resolve_left
    (fun im => h ⟨i,mem_inter.mpr ⟨im,iz⟩⟩))
  obtain ⟨z,zs,k⟩ := attach q hq (B q ∩ Z) inter_subset_left ⟨i,mem_inter.mpr ⟨iq,iz⟩⟩
  obtain ⟨zq,zz⟩ := mem_inter.mp zs
  refine ⟨z,zz,?_⟩
  rcases k with e|⟨u,uh,zu⟩
  · exact .inl ⟨⟨q,mem_insert_of_mem hq,e⟩,y,by simp,miss q hq z zq⟩
  obtain ⟨uq,out⟩ := mem_sdiff.mp uh
  exact .inr ⟨u,mem_sdiff.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨q,hq,uq⟩),
    fun uz => out (mem_inter.mpr ⟨uq,uz⟩)⟩,zu⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (a : P.Domain G r K b D U s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (xu : x ∈ U) (yu : y ∈ U)
    (xw : x ∈ W) (hi : 5 ≤ degIn J W x) (safe : (¬ Detachable J W x) ∨ W.card = 9)
    (yw : y ∈ A) (xy : G.Adj x y) (high : 5 ≤ degIn J W y)
    (sub : A ⊆ W.erase x) (dis : Disjoint M A) (ms : M ⊆ W ∩ fixed G s b)
    (pool : Q ⊆ U) (away : Q ⊆ s (!b)) (col : ColOn G A 4)
    (attach : ∀ q ∈ Q, AttachedTo G q (B q)) (ext : ∀ q ∈ Q, B q ⊆ fixed G s b \ W)
include m sel a sink j xu yu xw hi safe yw xy high sub dis ms pool away col attach ext

/-- At the departure x → w, each competing spare stays across until
the stop. Delete all its attached exterior fixed regions from the cut. -/
theorem Domain.rival_cut (hw : w ∈ Q) (few : degIn G A w ≤ 3) (mark : Marked G M {w,y} x) :
    2 ≤ crossing G A (((W.erase x) \ M) \ A) +
      crossing G (A \ fixed G s b) (((s b) \ W) \ (Q.erase w).biUnion B) := by
  classical
  have ys := j.sub (mem_of_mem_erase (sub yw))
  have ry := a.release _ yu ys
  have far (q) (hq : q ∈ Q) := Finset.disjoint_right.mp (a.cur.1.1.1 b).1.disj (away hq)
  have move (q) (hq : q ∈ Q) := a.exchange_high m sel xu (pool hq) (away hq) j xw hi
    ⟨y,ry,xy⟩ safe
  have meet (q) (hq : q ∈ Q) : G.Adj q y :=
    a.adjacent sel (pool hq) yu (fun e => far q hq (e.symm ▸ ys))
  have sat := (j.saturated (a.cur.1.1.1 b).1 (m.degree_le _) (mem_of_mem_erase (sub yw)) high).2.2.1
  have miss (q) (hq : q ∈ Q.erase w) (z) (hz : z ∈ B q) : ¬ G.Adj y z := by
    obtain ⟨zf,out⟩ := mem_sdiff.mp (ext q (mem_of_mem_erase hq) hz)
    exact fun e => out (mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨(mem_filter.mp zf).1,e⟩))).1
  let E := (Q.erase w).biUnion B
  have es : E ⊆ fixed G s b \ W :=
    biUnion_subset.mpr fun q hq => ext q (mem_of_mem_erase hq)
  have outside : w ∉ A := fun h => far w hw (j.sub (mem_of_mem_erase (sub h)))
  have here : {w,y} ⊆ exchange s b x w b := by simp [exchange,xy.ne.symm,ys]
  have result := a.spare_cut m sel sink j xu (insert_subset (pool hw) (singleton_subset_iff.mpr yu))
    (combine mark (fun q hq => attach q (mem_of_mem_erase hq)) miss)
    (union_subset (ms.trans inter_subset_right) (es.trans sdiff_subset))
    (insert_subset xu ((erase_subset ..).trans pool))
    (by
      intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact ⟨s,.refl,j.sub xw⟩
      exact ⟨_,.single (move q (mem_of_mem_erase h)),by simp [exchange]⟩)
    xw sub (disjoint_union_left.mpr ⟨dis,Finset.disjoint_left.mpr fun i h ia =>
      (mem_sdiff.mp (es h)).2 (mem_of_mem_erase (sub ia))⟩)
    yw ry xy (by simp only [mem_insert,mem_singleton]; rintro i (rfl|rfl) ne
                 · exact meet _ hw
                 · exact (ne rfl).elim)
    (move w hw) (by simp [exchange]; exact fun e => far w hw (e ▸ j.sub xw))
    (fun i h => by simp [exchange,(mem_erase.mp (sub h)).1,j.sub (mem_of_mem_erase (sub h))])
    here (by
      intro i h
      rcases mem_insert.mp h with rfl|k
      · exact xy
      exact meet _ (mem_of_mem_erase k)) (by
      apply Finset.disjoint_left.mpr
      intro i h k
      simp only [exchange,↓reduceIte,mem_insert,mem_erase] at k
      rcases mem_insert.mp h with rfl|l
      · exact far w hw (k.resolve_right (fun t => t.1 rfl) ▸ j.sub xw)
      exact far i (mem_of_mem_erase l) (k.resolve_left (mem_erase.mp l).1).2)
    (mem_insert_self ..) outside few col
  have inside : W.erase x \ (M ∪ E) = W.erase x \ M := by
    ext i
    have k : i ∈ E → i ∉ W := fun h => (mem_sdiff.mp (es h)).2
    simp only [mem_sdiff,mem_union,mem_erase]
    tauto
  have outer : ((s b) \ W) \ (M ∪ E) = ((s b) \ W) \ E := by
    ext i
    have k : i ∈ M → i ∈ W := fun h => (mem_inter.mp (ms h)).1
    simp only [mem_sdiff,mem_union]
    tauto
  rw [inside,outer] at result
  exact result


/-- The exterior endpoints attached to exactly one replacement. -/
def Exclusive (Q : Finset V) (B : V → Finset V) (w : V) :=
  B w \ (Q.erase w).biUnion B

/-- Private exits for one choice cannot pay for another. -/
theorem Domain.private_exits (hw : w ∈ Q) (few : degIn G A w ≤ 3)
    (mark : Marked G M {w,y} x) :
    2 ≤ (crossing G A (((W.erase x) \ M) \ A) +
      crossing G (A \ fixed G s b) (((s b) \ W) \ Q.biUnion B)) +
      crossing G (A \ fixed G s b) (Exclusive Q B w) := by
  classical
  have low := a.rival_cut m sel sink j xu yu xw hi safe yw xy high sub dis ms pool away col
    attach ext hw few mark
  let O := (s b) \ W
  let E := (Q.erase w).biUnion B
  have eq : Q.biUnion B = B w ∪ E := by
    unfold E
    exact (congrArg (fun l : Finset V => l.biUnion B) (insert_erase hw).symm).trans
      (by rw [biUnion_insert])
  have bo : B w ⊆ O := by
    intro i h
    obtain ⟨f,n⟩ := mem_sdiff.mp (ext w hw h)
    exact mem_sdiff.mpr ⟨(mem_filter.mp f).1,n⟩
  have split : O \ E = (O \ Q.biUnion B) ∪ Exclusive Q B w := by
    unfold Exclusive
    rw [eq]
    change O \ E = _ ∪ (B w \ E)
    ext i
    have k : i ∈ B w → i ∈ O := fun h => bo h
    simp only [mem_sdiff,mem_union]
    tauto
  have disj : Disjoint (O \ Q.biUnion B) (Exclusive Q B w) :=
    Finset.disjoint_left.mpr fun i h k => (mem_sdiff.mp h).2
      (mem_biUnion.mpr ⟨w,hw,(mem_sdiff.mp k).1⟩)
  rw [add_assoc]
  have c : crossing G (A \ fixed G s b) (O \ E) =
      crossing G (A \ fixed G s b) (O \ Q.biUnion B) +
      crossing G (A \ fixed G s b) (Exclusive Q B w) := by
    rw [split,crossing,sum_union disj]; rfl
  exact low.trans (Nat.add_le_add_left c.le _)

/-- Multiply the common part of the cut by the number of spares,
but count the exclusive exits only once, and the shared marked exits
not at all. -/
theorem Domain.family_cut (few : ∀ w ∈ Q, degIn G A w ≤ 3)
    (mark : ∀ w ∈ Q, Marked G M {w,y} x) :
    Q.card * 2 ≤ Q.card * (crossing G A (((W.erase x) \ M) \ A) +
      crossing G (A \ fixed G s b) (((s b) \ W) \ Q.biUnion B)) +
      crossing G (A \ fixed G s b) (Q.biUnion (Exclusive Q B)) := by
  have sep : Set.PairwiseDisjoint (↑Q : Set V) (Exclusive Q B) := by
    intro i _ l hl ne
    exact Finset.disjoint_left.mpr fun z hz k =>
      (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨ne.symm,hl⟩,(mem_sdiff.mp k).1⟩)
  have low := sum_le_sum (s := Q) fun w h => a.private_exits m sel sink j xu yu xw hi safe
    yw xy high sub dis ms pool away col attach ext h (few w h) (mark w h)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at low
  unfold crossing at *
  rw [sum_biUnion sep]
  exact low

#print axioms Domain.rival_cut
#print axioms Domain.family_cut
end ThreeEdges.Support.Policy
