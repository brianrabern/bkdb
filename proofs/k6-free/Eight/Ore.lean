import Eight.Family

/-! # The O₅ component at a minimum state -/
open Finset
open BK9.Hyper
open BK9.K6Free (edgeFam del_edgeFam hcol_edgeFam_iff hdeg_edgeFam wf_edgeFam
  oadj_edgeFam_iff pair_mem_edgeFam colOn_of_hcol_edgeFam)
namespace BK9.Eight.World
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem rem_iff {J : Finset V} (hJ : ¬ ColOn G J 4) {v : V} :
    Rem (edgeFam G J) 4 v ↔ v ∈ J ∧ ColOn G (J.erase v) 4 := by
  unfold Rem
  rw [del_edgeFam, hcol_edgeFam_iff (by norm_num)]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hv
    rw [erase_eq_of_notMem hv] at h
    exact hJ h
  · exact fun h => h.2

variable [Fintype V] {U : Finset V} {s : State V} {x : V} (w : World G U)

theorem ncol (hs : w.Valid s) : ¬ ColOn G s.1 4 := by
  obtain ⟨_,h⟩ := w.someHigh hs
  simpa only [insert_erase h.1] using h.2.1.not_colOn_left w.crit

theorem high_iff (hs : w.Valid s) {v : V} : High G U s.1 s.2 v ↔
    Rem (edgeFam G s.1) 4 v ∧ hdeg (edgeFam G s.1) v = 5 := by
  obtain ⟨_,h⟩ := w.someHigh hs
  rw [← mem_highs_iff_high w.crit w.deg w.free h,mem_highs,rem_iff (w.ncol hs)]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,(hdeg_edgeFam a).trans c⟩,
    fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,(hdeg_edgeFam a).symm.trans c⟩⟩

theorem ore (hs : w.Valid s) : HasO5 (edgeFam G s.1) := by
  obtain ⟨x,hx⟩ := w.someHigh hs
  have ctx : Ctx (edgeFam G s.1) := by
    refine ⟨wf_edgeFam _,fun c => w.ncol hs (colOn_of_hcol_edgeFam c),?_,?_⟩
    · intro v hv
      obtain ⟨a,b⟩ := (rem_iff (w.ncol hs)).mp hv
      rw [hdeg_edgeFam a]
      have e := hx.2.removable_degree w.crit w.deg w.free (v := v)
        (by rw [insert_erase hx.1]; exact a) (by rw [insert_erase hx.1]; exact b)
      rw [insert_erase hx.1] at e
      omega
    · intro a b ha hb u v ad
      obtain ⟨_,bj,ab⟩ := oadj_edgeFam_iff.mp ad
      exact w.outside (w.neigh hs ((w.high_iff hs).mpr ⟨ha,u⟩) (mem_anchors.mpr ⟨bj,ab⟩))
        (w.inRef hs ((w.high_iff hs).mpr ⟨hb,v⟩))
  rcases four_colour ctx ⟨x,((w.high_iff hs).mp hx).1⟩ with ⟨Q,c,cl⟩ | o
  · exact (w.free Q ⟨fun a ha b hb n => (pair_mem_edgeFam.mp (cl a ha b hb n)).2.2,c⟩).elim
  exact o

def Small (G : SimpleGraph V) [DecidableRel G.Adj] (s : State V) (v : V) : Prop :=
  ColOn G (s.1.erase v) 4 ∧ degIn G s.1 v = 4

structure View (s : State V) (x y : V) (T : Finset V) : Prop where
  other : High G U s.1 s.2 y
  ne : x ≠ y
  card : T.card = 3
  clique : G.IsClique (T : Set V)
  sub : T ⊆ w.B
  both : ∀ v ∈ T, G.Adj v x ∧ G.Adj v y
  low : ∀ v ∈ anchors G s.1 x, Small G s v
  rest : ∀ v ∈ anchors G s.1 x, v ∉ T → 3 ≤ degIn G w.B v

set_option maxHeartbeats 1500000 in
theorem view (hs : w.Valid s) (hx : High G U s.1 s.2 x) : ∃ y T, w.View s x y T := by
  obtain ⟨a,b,c,u,v,d,e,f,g,o⟩ := w.ore hs
  let N := o5Verts a b c u v d e f g
  let T : Finset V := {a,b,c}
  let F : Finset V := {d,e,f,g}
  have rem := ((w.high_iff hs).mp hx).1
  have inside : x ∈ N := by
    by_contra out
    obtain ⟨k,k1,k2⟩ := rem
    exact o5_not_hcol o.nodup ⟨k,k1,fun i hi =>
      k2 i (mem_del.mpr ⟨o.sub hi,fun j => out (o5Edges_sub hi j)⟩)⟩
  have all := o.rem ⟨x,rem⟩
  have hu := (w.high_iff hs).mpr ⟨all u o5r_x_mem,o.hdeg_x⟩
  have hv := (w.high_iff hs).mpr ⟨all v o5r_y_mem,o.hdeg_y⟩
  have uv := o5r_xy o.nodup
  have low : ∀ i ∈ N, i ≠ u → i ≠ v → Small G s i := by
    intro i hi iu iv
    obtain ⟨ij,ic⟩ := (rem_iff (w.ncol hs)).mp (all i hi)
    refine ⟨ic,?_⟩
    rw [← hdeg_edgeFam ij]
    simp only [N,o5Verts,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact o.hdeg_t₁
    · exact o.hdeg_t₂
    · exact o.hdeg_t₃
    · exact (iu rfl).elim
    · exact (iv rfl).elim
    · exact o.hdeg_f₁
    · exact o.hdeg_f₂
    · exact o.hdeg_g₁
    · exact o.hdeg_g₂
  have casesx : x = u ∨ x = v := by
    by_contra! h
    have i := (low x inside h.1 h.2).2
    have j := ((w.high_iff hs).mp hx).2
    rw [hdeg_edgeFam hx.1] at j
    omega
  have outsideUV : ∀ i ∈ anchors G s.1 x, i ∈ N ∧ i ≠ u ∧ i ≠ v := by
    intro i hi
    have n := w.outside (w.neigh hs hx hi)
    obtain ⟨ij,xi⟩ := mem_anchors.mp hi
    exact ⟨o5Edges_sub (o.comp {x,i} (pair_mem_edgeFam.mpr ⟨hx.1,ij,xi⟩)
      ⟨x,by simp,inside⟩) (by simp),fun eq => n (eq.symm ▸ w.inRef hs hu),
        fun eq => n (eq.symm ▸ w.inRef hs hv)⟩
  have adj : ∀ i ∈ T, G.Adj i u ∧ G.Adj i v := by
    intro i hi
    obtain ⟨l,r⟩ := o5r_adjT o.nodup o.sub hi
    exact ⟨(oadj_edgeFam_iff.mp l).2.2,(oadj_edgeFam_iff.mp r).2.2⟩
  have subT : T ⊆ w.B := by
    intro i hi
    obtain ⟨ij,_,iu⟩ := oadj_edgeFam_iff.mp (o5r_adjT o.nodup o.sub hi).1
    exact w.neigh hs hu (mem_anchors.mpr ⟨ij,iu.symm⟩)
  have subF : F ⊆ w.B := by
    intro i hi
    rcases (o5r_adjF o.nodup o.sub hi).1 with h|h
    · obtain ⟨ij,_,iu⟩ := oadj_edgeFam_iff.mp h
      exact w.neigh hs hu (mem_anchors.mpr ⟨ij,iu.symm⟩)
    · obtain ⟨ij,_,iv⟩ := oadj_edgeFam_iff.mp h
      exact w.neigh hs hv (mem_anchors.mpr ⟨ij,iv.symm⟩)
  have cl : G.IsClique (T : Set V) := by
    intro i hi j hj ij
    apply (pair_mem_edgeFam.mp (o.sub (show ({i,j} : Finset V) ∈ _ from ?_))).2.2
    simp only [T,mem_coe,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact (ij rfl).elim | solve | simp [o5Edges] | rw [pair_comm]; simp [o5Edges]
  have hn := o.nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,not_or,and_true] at hn
  have ct : T.card = 3 := by simp [T,hn]
  have cf : F.card = 4 := by simp [F,hn]
  have small : ∀ i ∈ anchors G s.1 x, Small G s i := by
    intro i hi
    obtain ⟨a1,a2,a3⟩ := outsideUV i hi
    exact low i a1 a2 a3
  have rest : ∀ i ∈ anchors G s.1 x, i ∉ T → 3 ≤ degIn G w.B i := by
    intro i hi no
    obtain ⟨a1,a2,a3⟩ := outsideUV i hi
    have m : i ∈ F := by
      simp only [N,o5Verts,F,T,mem_insert,mem_singleton] at a1 no ⊢
      tauto
    have sub : F.erase i ⊆ anchors G w.B i := by
      intro j hj
      obtain ⟨ne,hj'⟩ := mem_erase.mp hj
      exact mem_anchors.mpr ⟨subF hj',(oadj_edgeFam_iff.mp (o5r_adjFF o.sub m hj' ne.symm)).2.2⟩
    have l := card_le_card sub
    rw [card_erase_of_mem m,cf] at l
    exact l
  rcases casesx with rfl|rfl
  · exact ⟨v,T,hv,uv,ct,cl,subT,adj,small,rest⟩
  · exact ⟨u,T,hu,uv.symm,ct,cl,subT,fun i hi => (adj i hi).symm,small,rest⟩

end BK9.Eight.World
