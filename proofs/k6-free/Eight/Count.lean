import Eight.Choices

/-! # Counting edges to the fixed triangles -/
open Finset
open BK9.K6Free (markSet self_mem_markSet)
namespace BK9.Eight.World
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {s : State V} {x y t : V} (w : World G U)

def matesOf (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (t : V) :=
  insert t (anchors G B t)

theorem fixedTri (ht : t ∈ w.L) (hx : x ∈ w.M) (a : G.Adj t x) :
    let T := matesOf G w.B t
    G.IsNClique 3 T ∧ x ∉ T ∧ ∀ z ∈ T, G.Adj x z := by
  obtain ⟨s,hs,h⟩ := w.memM.mp hx
  obtain ⟨y,T,o⟩ := w.view hs h
  have i : t ∈ T := w.triangle hs h o ▸ (show t ∈ anchors G w.L x from mem_anchors.mpr ⟨ht,a.symm⟩)
  dsimp only [matesOf]
  rw [(w.mates hs h o i).2,insert_erase i]
  exact ⟨⟨o.clique,o.card⟩,fun j => w.outside (o.sub j) (w.inRef hs h),
    fun z hz => (o.both z hz).1.symm⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem grow {C : Finset V} {n : ℕ} (cl : G.IsNClique n C)
    (out : x ∉ C) (all : ∀ z ∈ C, G.Adj x z) : G.IsNClique (n+1) (insert x C) := by
  refine ⟨?_,by rw [card_insert_of_notMem out,cl.2]⟩
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl|l <;> rcases mem_insert.mp hj with rfl|r
  · exact (ne rfl).elim
  · exact all j r
  · exact (all i l).symm
  · exact cl.1 l r ne

theorem independent (ht : t ∈ w.L) (hx : x ∈ w.M) (hy : y ∈ w.M)
    (a : G.Adj t x) (b : G.Adj t y) (e : G.Adj x y) : False := by
  obtain ⟨c,i,j⟩ := w.fixedTri ht hx a
  obtain ⟨_,k,l⟩ := w.fixedTri ht hy b
  apply w.free (insert x (insert y (matesOf G w.B t)))
  refine grow (grow c k l) (fun z => i ((mem_insert.mp z).resolve_left e.ne)) ?_
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · exact e
  exact j _ h

theorem partialM (hs : w.Valid s) (ht : t ∈ w.L) (hx : x ∈ w.M)
    (xr : x ∈ s.2) (a : G.Adj t x) : Partial G s.2 t x := by
  obtain ⟨b,hb,h⟩ := w.memM.mp hx
  obtain ⟨p,hp,_,tr⟩ := w.track hb h (w.info hs).1
  have n : x ≠ p := fun e => disjoint_left.mp (w.part hs).1 hp (e ▸ xr)
  refine ⟨_,tr,mem_erase.mpr ⟨n,self_mem_markSet⟩,?_⟩
  have d := (w.triple hx).1
  have k : 1 < ((w.D x).erase p).card := by
    by_cases m : p ∈ w.D x
    · rw [card_erase_of_mem m,d.2.1]; decide
    rw [erase_eq_of_notMem m,d.2.1]; decide
  obtain ⟨y,hy,ne⟩ := exists_mem_ne k x
  obtain ⟨np,m⟩ := mem_erase.mp hy
  exact ⟨y,mem_erase.mpr ⟨np,(w.refTri hb h).2 m⟩,fun b =>
    w.independent ht hx ((w.triple hx).2 m) a b (d.2.2.1 self_mem_markSet m ne.symm)⟩

theorem activePair (hs : w.Valid s) (h : High G U s.1 s.2 x)
    (ht : t ∈ w.L) (a : G.Adj t x) :
    Small G s t ∧ ∃ y, High G U s.1 s.2 y ∧ x ≠ y ∧ G.Adj t y ∧
      anchors G (w.M ∩ s.1) t = {x,y} := by
  obtain ⟨y,T,o⟩ := w.view hs h
  have i : t ∈ T := w.triangle hs h o ▸ (show t ∈ anchors G w.L x from mem_anchors.mpr ⟨ht,a.symm⟩)
  have b := (o.both t i).2
  refine ⟨o.low _ (mem_anchors.mpr ⟨w.base hs (o.sub i),a.symm⟩),y,o.other,o.ne,b,?_⟩
  ext z
  constructor
  · intro j
    obtain ⟨m,e⟩ := mem_anchors.mp j
    obtain ⟨p,q⟩ := mem_inter.mp m
    have k : z ∈ anchors G s.1 t := mem_anchors.mpr ⟨q,e⟩
    rw [(w.mates hs h o i).1] at k
    rcases mem_insert.mp k with rfl|l
    · exact mem_insert_self _ _
    rcases mem_insert.mp l with rfl|r
    · simp
    exact (w.outside (o.sub (mem_erase.mp r).2) (w.refM p)).elim
  · intro j
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl
    · exact mem_anchors.mpr ⟨mem_inter.mpr ⟨w.possible hs h,h.1⟩,a⟩
    · exact mem_anchors.mpr ⟨mem_inter.mpr ⟨w.possible hs o.other,o.other.1⟩,b⟩

theorem capacity (ht : t ∈ w.L) : degIn G w.M t ≤ 3 := by
  obtain ⟨x,hx,a⟩ := (w.memL.mp ht).2.2
  obtain ⟨s,hs,h⟩ := w.memM.mp hx
  obtain ⟨sm,y,_,_,_,eq⟩ := w.activePair hs h ht a
  have l : (anchors G (w.M ∩ s.2) t).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,ei⟩ := mem_anchors.mp hi
    obtain ⟨mj,ej⟩ := mem_anchors.mp hj
    obtain ⟨pi,qi⟩ := mem_inter.mp mi
    obtain ⟨pj,qj⟩ := mem_inter.mp mj
    exact w.one hs sm ei ej (w.partialM hs ht pi qi ei) (w.partialM hs ht pj qj ej)
  have sub : anchors G w.M t ⊆ insert x (insert y (anchors G (w.M ∩ s.2) t)) := by
    intro i hi
    obtain ⟨m,e⟩ := mem_anchors.mp hi
    rcases w.loc hs m with j|j
    · have k : i ∈ anchors G (w.M ∩ s.1) t := mem_anchors.mpr ⟨mem_inter.mpr ⟨m,j⟩,e⟩
      rw [eq,mem_insert,mem_singleton] at k
      simp only [mem_insert]
      tauto
    exact mem_insert_of_mem (mem_insert_of_mem (mem_anchors.mpr ⟨mem_inter.mpr ⟨m,j⟩,e⟩))
  have r := (card_le_card sub).trans (card_insert_le _ _)
  have k := card_insert_le y (anchors G (w.M ∩ s.2) t)
  unfold degIn
  omega

theorem covered (ht : t ∈ w.L) (hs : w.Valid s)
    (a : (anchors G (w.M ∩ s.1) t).Nonempty) :
    (anchors G (w.M ∩ w.root.1) t).Nonempty := by
  induction hs with
  | refl => exact a
  | @tail s b path st ih =>
    obtain ⟨x,p,hx,hp,_,_,rfl⟩ := st
    apply ih
    obtain ⟨i,hi⟩ := a
    obtain ⟨m,e⟩ := mem_anchors.mp hi
    obtain ⟨mi,ij⟩ := mem_inter.mp m
    rcases mem_insert.mp ij with rfl|j
    · have hv : w.Valid (move s x i) := path.tail
        ⟨x,i,hx,hp,w.inRef path hx,w.refM mi,rfl⟩
      have high := Step.high w.crit w.deg w.free hx hp.1
      obtain ⟨_,y,hy,ne,b,_⟩ := w.activePair hv high ht e
      have yj := (mem_erase.mp ((mem_insert.mp hy.1).resolve_left ne.symm)).2
      exact ⟨y,mem_anchors.mpr ⟨mem_inter.mpr ⟨w.possible hv hy,yj⟩,b⟩⟩
    exact ⟨i,mem_anchors.mpr ⟨mem_inter.mpr ⟨mi,(mem_erase.mp j).2⟩,e⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem incidence (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ i ∈ A, degIn G B i = ∑ j ∈ B, degIn G A j := by
  simp only [degIn,anchors,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [G.adj_comm]

include w in
theorem impossible : False := by
  have h1 : w.M.card * 3 ≤ w.L.card * 3 := calc
    _ = ∑ x ∈ w.M, degIn G w.L x := by
      simp only [sum_congr rfl (fun x h => w.three h : ∀ x ∈ w.M, degIn G w.L x = 3),
        sum_const,smul_eq_mul]
    _ = ∑ t ∈ w.L, degIn G w.M t := incidence G _ _
    _ ≤ ∑ _t ∈ w.L, 3 := sum_le_sum fun _ ht => w.capacity ht
    _ = _ := by simp
  have start : w.Valid w.root := .refl
  have h2 : w.L.card < (w.M ∩ w.root.1).card * 3 := calc
    _ = ∑ _t ∈ w.L, 1 := by simp
    _ < ∑ t ∈ w.L, degIn G (w.M ∩ w.root.1) t := by
      apply sum_lt_sum
      · intro t ht
        obtain ⟨x,m,e⟩ := (w.memL.mp ht).2.2
        obtain ⟨_,hs,h⟩ := w.memM.mp m
        exact card_pos.mpr (w.covered ht hs ⟨x,mem_anchors.mpr ⟨mem_inter.mpr ⟨m,h.1⟩,e⟩⟩)
      · obtain ⟨x,hx⟩ := w.someHigh start
        obtain ⟨t,j⟩ := card_pos.mp (show 0 < (anchors G w.L x).card from
          (show 0 < degIn G w.L x by rw [w.three (w.possible start hx)]; decide))
        obtain ⟨ht,e⟩ := mem_anchors.mp j
        obtain ⟨_,y,_,ne,_,eq⟩ := w.activePair start hx ht e.symm
        exact ⟨t,ht,by rw [degIn,eq,card_pair ne]; decide⟩
    _ = ∑ x ∈ w.M ∩ w.root.1, degIn G w.L x := incidence G _ _
    _ = _ := by
      rw [sum_congr rfl (show ∀ x ∈ w.M ∩ w.root.1, degIn G w.L x = 3 from
        fun _ h => w.three (mem_inter.mp h).1),sum_const,smul_eq_mul]
  have h3 := w.supply _ start
  omega

end BK9.Eight.World
