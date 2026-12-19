import Seven.SixClique

/-! Smallest induced obstruction that lifts its removable vertices. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B Q : Finset V} {x y z : V}

def Lifts (G : SimpleGraph V) (J L : Finset V) : Prop :=
  L ⊆ J ∧ ¬ ColOn G L 5 ∧ removable G L 5 ⊆ removable G J 5

structure Kernel (G : SimpleGraph V) [DecidableRel G.Adj] (J L : Finset V) : Prop where
  sub : L ⊆ J
  bad : ¬ ColOn G L 5
  rem : removable G L 5 ⊆ removable G J 5
  least : ∀ S, Lifts G J S → L.card ≤ S.card
  deg : ∀ x ∈ J, degIn G J x ≤ 6
  hole : (removable G J 5).Nonempty
  free : ∀ Q ⊆ J, ¬ G.IsNClique 6 Q

theorem kernel_exists (bad : ¬ ColOn G J 5)
    (deg : ∀ x ∈ J, degIn G J x ≤ 6) (hole : (removable G J 5).Nonempty)
    (free : ∀ Q ⊆ J, ¬ G.IsNClique 6 Q) : ∃ L, Kernel G J L := by
  classical
  let S := J.powerset.filter (Lifts G J)
  have h : J ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Subset.rfl,bad,Subset.rfl⟩
  obtain ⟨L,hl,m⟩ := exists_min_image S card ⟨J,h⟩
  obtain ⟨a,b,c⟩ := (mem_filter.mp hl).2
  exact ⟨L,a,b,c,fun T ht => m _ (mem_filter.mpr ⟨mem_powerset.mpr ht.1,ht⟩),deg,hole,free⟩

namespace Kernel
theorem restrict (k : Kernel G J L) (hx : x ∈ removable G J 5) : x ∈ removable G L 5 := by
  obtain ⟨_,c⟩ := mem_removable.mp hx
  refine mem_removable.mpr ⟨?_,c.mono (erase_subset_erase x k.sub)⟩
  by_contra h
  apply k.bad (c.mono ?_)
  intro v hv
  exact mem_erase.mpr ⟨by grind,k.sub hv⟩

theorem low (k : Kernel G J L) (hx : x ∈ L) : 5 ≤ degIn G L x := by
  by_contra! d
  refine (card_lt_card (erase_ssubset hx)).not_ge (k.least (L.erase x)
    ⟨(erase_subset ..).trans k.sub,fun c => k.bad (colOn_of_degIn_lt c d),?_⟩)
  intro v hv
  obtain ⟨h,c⟩ := mem_removable.mp hv
  rw [erase_right_comm] at c
  exact k.rem (mem_removable.mpr ⟨(mem_erase.mp h).2,colOn_of_degIn_lt c
    ((degIn_mono (erase_subset ..) x).trans_lt d)⟩)

theorem high (k : Kernel G J L) (hx : x ∈ L) : degIn G L x ≤ 6 :=
  (degIn_mono k.sub x).trans (k.deg x (k.sub hx))

theorem full (k : Kernel G J L) (hx : x ∈ highs G L) :
    x ∈ removable G J 5 ∧ degIn G J x = 6 ∧ ∀ y ∈ J, G.Adj x y → y ∈ L := by
  obtain ⟨a,b,d⟩ := mem_highs.mp hx
  have e := le_antisymm (k.deg x (k.sub a)) (d ▸ degIn_mono k.sub x)
  have ee : anchors G L x = anchors G J x :=
    eq_of_subset_of_card_le (filter_subset_filter _ k.sub) (show degIn G J x ≤ degIn G L x by omega)
  refine ⟨k.rem (mem_removable.mpr ⟨a,b⟩),e,fun y hy he => ?_⟩
  have h : y ∈ anchors G L x := by rw [ee]; exact mem_anchors.mpr ⟨hy,he⟩
  exact (mem_anchors.mp h).1

theorem high_fork (k : Kernel G J L) : ∃ x ∈ highs G L, 2 ≤ degIn G (highs G L) x := by
  obtain ⟨y,hy⟩ := k.hole
  by_contra! h
  obtain ⟨Q,s,c⟩ := matchingTheorem_of_hyper (G := G) Hyper.hyperMatching L k.bad
    ⟨y,k.restrict hy⟩ (fun _ hx => k.high (mem_removable.mp hx).1)
    (fun v hv => Nat.le_of_lt_succ (h v hv))
  exact k.free Q (s.trans k.sub) c

theorem high_count (k : Kernel G J L) : 3 ≤ (highs G L).card := by
  obtain ⟨x,hx,d⟩ := k.high_fork
  have s : anchors G (highs G L) x ⊆ (highs G L).erase x :=
    fun _ h => mem_erase_of_mem_anchors h
  have := d.trans (card_le_card s)
  have := card_erase_add_one hx
  omega

theorem total (k : Kernel G J L) : 5 * L.card + 3 ≤ e2 G L := by
  have sub : highs G L ⊆ L := fun v h => (mem_highs.mp h).1
  have h := k.high_count
  have hc := card_sdiff_add_card_eq_card sub
  have e := sum_sdiff (f := degIn G L) sub
  have s := sum_le_sum (s := L \ highs G L) (fun v hv => k.low (mem_sdiff.mp hv).1)
  have t := sum_congr (s₁ := highs G L) rfl (fun v hv => (mem_highs.mp hv).2.2)
  rw [sum_const,smul_eq_mul] at s t
  unfold e2
  change (∑ i ∈ highs G L, degIn G L i) = (highs G L).card * 6 at t
  omega

/-- If fewer than five edges separate A and B, every colouring after
an omission in the uncolourable side extends to both sides. -/
theorem cut_aux (k : Kernel G J L) (eq : A ∪ B = L) (dj : Disjoint A B)
    (hn : A.Nonempty) (ha : ColOn G A 5) : 5 ≤ links G A B := by
  by_contra! h
  have sb : B ⊆ L := eq ▸ subset_union_right
  have lt : B ⊂ L := by
    obtain ⟨v,hv⟩ := hn
    exact (ssubset_iff_of_subset sb).mpr ⟨v,eq ▸ mem_union_left _ hv,disjoint_left.mp dj hv⟩
  refine (card_lt_card lt).not_ge (k.least B ⟨sb.trans k.sub,?_,?_⟩)
  · intro hb
    exact k.bad (eq ▸ color_join ha hb h)
  · intro v hv
    obtain ⟨b,hc⟩ := mem_removable.mp hv
    apply k.rem
    refine mem_removable.mpr ⟨sb b,?_⟩
    have hl := (links_mono G (Subset.rfl (s := A)) (erase_subset v B)).trans_lt h
    have hh := color_join ha hc hl
    rwa [← eq,erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp dj b)]

theorem cut_lower (k : Kernel G J L) (eq : A ∪ B = L) (dj : Disjoint A B)
    (a : A.Nonempty) (b : B.Nonempty) : 5 ≤ links G A B := by
  obtain ⟨v,hv⟩ := k.hole
  obtain ⟨hl,hc⟩ := mem_removable.mp (k.restrict hv)
  rw [← eq] at hl hc
  rcases mem_union.mp hl with ha|hb
  · rw [links_symm]
    exact k.cut_aux ((union_comm _ _).trans eq) dj.symm b (hc.mono fun u hu =>
      mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp dj ha hu,mem_union_right _ hu⟩)
  · exact k.cut_aux eq dj a (hc.mono fun u hu =>
      mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp dj hu hb,mem_union_left _ hu⟩)

end Kernel
end BK9.Reverse

/-! The two-node covering case for the kernel. Pick the colour of z first on
both cliques. A relative shift of the other four colours then suffices. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B : Finset V} {z : V}

namespace Kernel

theorem large (k : Kernel G J L) : 7 ≤ L.card := by
  obtain ⟨x,hx,d⟩ := k.high_fork
  obtain ⟨a,b,h⟩ := mem_highs.mp hx
  have hsub : anchors G L x ⊆ L.erase x := fun _ hv => mem_erase_of_mem_anchors hv
  have := card_le_card hsub
  have := card_erase_add_one a
  unfold degIn at h
  omega

theorem miss (k : Kernel G J L) (ha : G.IsNClique 5 A) (s : A ⊆ J) (hz : z ∈ J) :
    (A \ anchors G A z).Nonempty := by
  by_contra! h
  apply k.free (insert z A) (insert_subset_iff.mpr ⟨hz,s⟩)
  refine ha.insert fun b hb => ?_
  have hm : b ∈ anchors G A z := by
    by_contra n
    have g := mem_sdiff.mpr ⟨hb,n⟩
    rw [h] at g
    exact notMem_empty b g
  exact (mem_anchors.mp hm).2

theorem neighbours_other (k : Kernel G J L) (ha : G.IsNClique 5 A) (s : A ⊆ J)
    (t : B ⊆ J) (d : Disjoint A B) : ∀ x ∈ A, degIn G B x ≤ 2 := by
  intro x hx
  have := (degIn_mono (union_subset s t) x).trans (k.deg _ (s hx))
  rw [degIn_union d] at this
  have := clique_deg ha hx
  omega

theorem avoid (k : Kernel G J L) (ha : G.IsNClique 5 A) (hb : G.IsNClique 5 B)
    (s : A ⊆ J) (t : B ⊆ J) (d : Disjoint A B) (hz : z ∈ J) (e : links G A B ≤ 3) :
    ∃ x ∈ A, ∃ y ∈ B, ¬ G.Adj z x ∧ ¬ G.Adj z y ∧ ¬ G.Adj x y := by
  let M := A \ anchors G A z
  let N := B \ anchors G B z
  obtain ⟨a,am⟩ := k.miss ha s hz
  obtain ⟨b,bn⟩ := k.miss hb t hz
  by_contra! no
  have comp : ∀ x ∈ M, ∀ y ∈ N, G.Adj x y := by
    intro x hx y hy
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    obtain ⟨l,m⟩ := mem_sdiff.mp hy
    exact no x i y l (fun f => j (mem_anchors.mpr ⟨i,f⟩)) (fun f => m (mem_anchors.mpr ⟨l,f⟩))
  have le : ∀ x ∈ M, N.card ≤ degIn G B x := by
    intro x hx
    exact card_le_card fun y hy => mem_anchors.mpr ⟨(mem_sdiff.mp hy).1,comp x hx y hy⟩
  have ln := (le a am).trans (k.neighbours_other ha s t d a (mem_sdiff.mp am).1)
  have lm : M.card ≤ 2 := by
    refine le_trans ?_ (k.neighbours_other hb t s d.symm b (mem_sdiff.mp bn).1)
    exact card_le_card fun x hx => mem_anchors.mpr ⟨(mem_sdiff.mp hx).1,(comp x hx b bn).symm⟩
  have cnt : 4 ≤ M.card + N.card := by
    have h := (degIn_mono (union_subset s t) z).trans (k.deg z hz)
    rw [degIn_union d] at h
    have p := card_sdiff_add_card_eq_card (show anchors G A z ⊆ A from filter_subset ..)
    have q := card_sdiff_add_card_eq_card (show anchors G B z ⊆ B from filter_subset ..)
    unfold M N
    unfold degIn at h
    rw [ha.card_eq] at p
    rw [hb.card_eq] at q
    omega
  have sum : (∑ _x ∈ M, N.card) ≤ 3 :=
    (sum_le_sum le).trans ((links_mono G (show M ⊆ A from sdiff_subset) Subset.rfl).trans e)
  rw [sum_const,smul_eq_mul,show M.card = 2 by omega, show N.card = 2 by omega] at sum
  contradiction

theorem impossible_pair (k : Kernel G J L) (ha : G.IsNClique 5 A) (hb : G.IsNClique 5 B)
    (d : Disjoint A B) (eq : L = insert z (A ∪ B)) (e : links G A B ≤ 3) : False := by
  have s : insert z (A ∪ B) ⊆ J := eq ▸ k.sub
  obtain ⟨hz,u⟩ := insert_subset_iff.mp s
  obtain ⟨x,hx,y,hy,zx,zy,xy⟩ := k.avoid ha hb (subset_union_left.trans u)
    (subset_union_right.trans u) d hz e
  have c4 : ColOn G (A.erase x ∪ B.erase y) 4 := by
    apply color_join
    · apply colOn_of_card_le; rw [card_erase_of_mem hx,ha.card_eq]
    · apply colOn_of_card_le; rw [card_erase_of_mem hy,hb.card_eq]
    · exact Nat.lt_succ_of_le ((links_mono G (erase_subset ..) (erase_subset ..)).trans e)
  have c1 : ColOn G {x,y,z} 1 := by
    refine ⟨fun _ => 0,by simp,?_⟩
    have xz := fun h : G.Adj x z => zx h.symm
    have yz := fun h : G.Adj y z => zy h.symm
    have yx := fun h : G.Adj y x => xy h.symm
    simp [zx,zy,xy]
    exact ⟨xz,yx,yz⟩
  apply k.bad
  apply (colOn_union_add c4 c1).mono
  rw [eq]
  intro v
  simp only [mem_insert,mem_erase,mem_union,mem_singleton]
  tauto

end Kernel
end BK9.Reverse

/-! In the six-clique-free case none of the sparsely attached nodes
can touch a least obstruction with lifting. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P W N : Finset V} {z : V} {X Y : Finset (Finset V)}

namespace Kernel
theorem meets (k : Kernel G J L) (c : G.IsNClique 5 P) (s : P ⊆ J)
    (h : ¬ Disjoint L P) : 4 ≤ (P ∩ L).card := by
  obtain ⟨p,pl,pp⟩ := not_disjoint_iff.mp h
  have t := (degIn_mono (union_subset k.sub ((sdiff_subset (t := L)).trans s)) p).trans
    (k.deg p (k.sub pl))
  rw [degIn_union disjoint_sdiff_self_right] at t
  have b : (P \ L).card ≤ degIn G (P \ L) p := by
    apply card_le_card
    intro x hx
    exact mem_anchors.mpr ⟨hx,c.isClique pp (mem_sdiff.mp hx).1
      (by rintro rfl; exact (mem_sdiff.mp hx).2 pl)⟩
  have := k.low pl
  have := card_sdiff_add_card_inter P L
  have := c.card_eq
  omega

theorem outside (k : Kernel G J L) (n : Nodes G (J.erase z) Y)
    (t : ∀ P ∈ Y, ¬ Disjoint L P) :
    e2 G (cut Y ∩ L) + 8 * (cut Y \ L).card ≤ e2 G (cut Y) := by
  have h : ∀ x ∈ cut Y \ L, 4 ≤ degIn G (cut Y ∩ L) x := by
    intro x hx
    obtain ⟨w,g⟩ := mem_sdiff.mp hx
    obtain ⟨Q,hq,xq⟩ := mem_biUnion.mp w
    have c := (n Q hq).2.1
    refine (k.meets c ((n Q hq).1.trans (erase_subset ..)) (t Q hq)).trans (card_le_card ?_)
    intro y hy
    obtain ⟨p,u⟩ := mem_inter.mp hy
    exact mem_anchors.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨Q,hq,p⟩,u⟩,
      c.isClique xq p (by rintro rfl; contradiction)⟩
  have b := sum_le_sum h
  rw [sum_const,smul_eq_mul] at b
  change _ ≤ links G _ _ at b
  have d : Disjoint (cut Y \ L) (cut Y ∩ L) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 (mem_inter.mp hv).2
  have e := edges_join G d
  rw [sdiff_union_inter] at e
  omega

theorem remainder (k : Kernel G J L) (hz : z ∈ L) (s : A ⊆ L) (u : z ∉ A)
    (h : L \ insert z A ⊆ N) (neq : L ≠ insert z A) :
    5 * A.card + 5 ≤ e2 G A + 2 * links G A N + 6 := by
  let C := L \ insert z A
  have sub := insert_subset_iff.mpr ⟨hz,s⟩
  have eq : insert z A ∪ C = L := union_sdiff_of_subset sub
  have dc : Disjoint (insert z A) C := disjoint_sdiff_self_right
  have nc : C.Nonempty := by
    by_contra! e
    rw [e,union_empty] at eq
    exact neq eq.symm
  have b := k.cut_lower eq dc (insert_nonempty ..) nc
  have d : Disjoint A {z} := disjoint_singleton_right.mpr u
  rw [← union_singleton] at eq dc b
  rw [links_symm,links_union G _ d,links_symm G C A,links_symm G C {z}] at b
  have a := sum_le_sum (s := A) fun x hx => k.low (s hx)
  rw [sum_const,smul_eq_mul] at a
  change _ ≤ links G A L at a
  rw [← eq,links_union G _ dc,links_union G _ d,links_symm G A {z}] at a
  have g := k.high hz
  rw [← eq,degIn_union dc,degIn_union d] at g
  change _ ≤ links G A A + _ + _ at a
  simp only [links, sum_singleton] at a b
  have l := links_mono G (Subset.rfl (s := A)) h
  unfold links at l ⊢
  unfold e2
  change (∑ v ∈ A, degIn G C v) ≤ _ at l
  omega

theorem miss_marks (k : Kernel G J L) (hz : z ∈ L) (m : Marks G (J.erase z) X) :
    Disjoint L (cut X) := by
  classical
  by_contra bad
  let Y := X.filter (fun P => ¬ Disjoint L P)
  let A := cut Y ∩ L
  let N := keep (J.erase z) X
  have s : Y ⊆ X := filter_subset ..
  have n := m.nodes.mono s
  have mem : ∀ x ∈ L, x ∈ cut X → x ∈ A := by
    intro x hx h
    obtain ⟨Q,q,u⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨Q,mem_filter.mpr
      ⟨q,fun d => disjoint_left.mp d hx u⟩,u⟩,hx⟩
  obtain ⟨x,hx,h⟩ := not_disjoint_iff.mp bad
  obtain ⟨Q,q,_⟩ := mem_biUnion.mp (mem_inter.mp (mem x hx h)).1
  have yn : Y.Nonempty := ⟨Q,q⟩
  have u : z ∉ A := fun e => (mem_erase.mp (n.sub (mem_inter.mp e).1)).1 rfl
  have sub : A ⊆ L := inter_subset_right
  have o := k.outside n (fun _ h => (mem_filter.mp h).2)
  have t : A ⊆ cut Y := inter_subset_left
  have l := links_mono G t (Subset.rfl (s := N))
  have b : e2 G (cut Y) + 2 * links G (cut Y) N < 24 * Y.card := m.sparse s yn
  have even := even_edges G (cut Y)
  have c := card_sdiff_add_card_inter (cut Y) L
  change _ + A.card = _ at c
  change e2 G A + _ ≤ _ at o
  rw [n.count] at c
  have d : L \ insert z A ⊆ N := by
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    simp only [mem_insert, not_or] at b
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨b.1,k.sub a⟩,fun f => b.2 (mem v a f)⟩
  have eq : L = insert z A := by
    by_contra ne
    have := k.remainder hz sub u d ne
    omega
  have le := k.total
  have large := k.large
  have up := (degIn_mono sub z).trans (k.high hz)
  rw [eq,card_insert_of_notMem u,e2_insert u] at le
  rw [eq,card_insert_of_notMem u] at large
  have same := eq_of_subset_of_card_le t (by rw [n.count]; omega)
  have two : Y.card = 2 := by omega
  have sp : e2 G (cut Y) ≤ 46 := by omega
  rw [same] at eq
  obtain ⟨P,R,ne,g⟩ := card_eq_two.mp two
  rw [g] at n eq sp
  have hp : P ∈ ({P,R} : Finset (Finset V)) := by simp
  have hr : R ∈ ({P,R} : Finset (Finset V)) := by simp
  have cp := (n _ hp).2.1
  have cr := (n _ hr).2.1
  have dj : Disjoint P R := n.disj hp hr ne
  simp only [cut,biUnion_insert,singleton_biUnion,id] at eq sp
  rw [edges_join G dj,five_edges cp,five_edges cr] at sp
  exact k.impossible_pair cp cr dj eq (by omega)

end Kernel
end BK9.Reverse

/-! Moving an unmarked omission without changing any marked node. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P : Finset V} {y z : V} {X Y : Finset (Finset V)}

/-- The overlap required for exchanges. -/
def Overlap (G : SimpleGraph V) : Prop :=
  ∀ A B, G.IsNClique 6 A → G.IsNClique 6 B → Hit A B → 5 ≤ (A ∩ B).card

omit [DecidableRel G.Adj] in
theorem Overlap.parts (a : Overlap G) : Parts G := by
  intro A B C ca cb cc h g d
  have u : A ∩ B ∪ (B ∩ C) ⊆ B := union_subset inter_subset_right inter_subset_left
  have e := card_le_card u
  rw [card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_right d),
    cb.card_eq] at e
  have := a _ _ ca cb h
  have := a _ _ cb cc g
  omega

omit [DecidableEq V] in
theorem miss_deg (s : ∀ v ∈ A, ¬ G.Adj z v) : degIn G A z = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun _ hv =>
    s _ (mem_anchors.mp hv).1 (mem_anchors.mp hv).2

omit [DecidableEq V] in
theorem miss_of_deg (s : degIn G A z = 0) : ∀ v ∈ A, ¬ G.Adj z v := by
  intro x hx e
  have t : x ∈ anchors G A z := mem_anchors.mpr ⟨hx,e⟩
  rw [card_eq_zero.mp s] at t
  exact notMem_empty _ t

omit [DecidableRel G.Adj] in
theorem Nodes.lower (n : Nodes G J X) (m : y ∉ cut X) : Nodes G (J.erase y) X := by
  intro Q hq
  obtain ⟨s,c,K,hk,u,f⟩ := n _ hq
  refine ⟨?_,c,K,hk,u,fun R hr a v hv => f _ hr a (mem_inter.mpr
    ⟨(mem_inter.mp hv).1,(mem_erase.mp (mem_inter.mp hv).2).2⟩)⟩
  intro v hv
  exact mem_erase.mpr ⟨by rintro rfl; exact m (mem_biUnion.mpr ⟨Q,hq,hv⟩),s hv⟩

theorem Nodes.raise (a : Overlap G) (n : Nodes G (J.erase z) X)
    (h : degIn G (cut X) z = 0) : Nodes G J X := by
  intro Q hq
  obtain ⟨s,c,K,hk,u,f⟩ := n _ hq
  refine ⟨s.trans (erase_subset ..),c,K,hk,u,fun R hr r v hv => ?_⟩
  obtain ⟨vr,vj⟩ := mem_inter.mp hv
  apply f _ hr r
  refine mem_inter.mpr ⟨vr,mem_erase.mpr ⟨?_,vj⟩⟩
  rintro rfl
  have d : Disjoint (R ∩ K) Q := by
    apply disjoint_left.mpr
    intro w hw wq
    exact miss_of_deg h w (mem_biUnion.mpr ⟨Q,hq,wq⟩)
      (hr.isClique vr (mem_inter.mp hw).1 (mem_erase.mp (s wq)).1.symm)
  have e := card_le_card (union_subset (inter_subset_right (s₁ := R)) u)
  rw [card_union_of_disjoint d,hk.card_eq,c.card_eq] at e
  have := a _ _ hr hk r
  omega

theorem erase_score (hy : y ∈ J) (m : y ∉ cut X) :
    score G (J.erase y) X + 2 * degIn G (keep J X) y = score G J X := by
  have e := e2_erase (G := G) (show y ∈ keep J X from mem_sdiff.mpr ⟨hy,m⟩)
  have eq : (keep J X).erase y = keep (J.erase y) X := by ext; simp [keep,and_assoc]
  rw [eq] at e
  unfold score
  omega

variable [Fintype V]

theorem Best.preserves (b : Best G (J.erase y) X) (hy : y ∈ J) (hz : z ∈ J)
    (d : degIn G J y ≤ 6) (f : degIn G J z = 6)
    (s : MaxSplit G (J.erase z)) (a : Overlap G) (n : Marks G (J.erase z) Y)
    (m : y ∉ cut Y) (h : degIn G (cut Y) z = 0) :
    Best G (J.erase z) X ∧ degIn G J y = 6 ∧ degIn G (cut X) y = 0 ∧ degIn G (cut X) z = 0 := by
  have r := Nodes.raise a n.nodes h
  have k := b.marks.best Y (r.lower m)
  have u := b.minScore _ _ s n
  have t := erase_score (G := G) hy m
  have v := erase_score (G := G) hz (X := Y) (fun g => (mem_erase.mp (n.nodes.sub g)).1 rfl)
  have p (x : V) : degIn G J x = degIn G (cut Y) x + degIn G (keep J Y) x := by
    unfold keep
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset r.sub]
  have := p y
  have := p z
  have e : score G (J.erase z) Y = score G (J.erase y) X := by omega
  have eq : score G (J.erase y) Y = score G (J.erase y) X := by omega
  have l := b.marks.le (show Peak G (J.erase y) Y from
    ⟨r.lower m,fun W w => (b.marks.best _ w).trans eq.ge⟩)
  have w := b.minKeep _ _ s n e
  have c := n.nodes.size
  have g := b.marks.nodes.size
  rw [card_erase_of_mem hz] at c
  rw [card_erase_of_mem hy] at g
  have eqXY := eq_of_subset_of_card_le l (by omega)
  subst Y
  exact ⟨b.change s n e (by omega),by omega,by omega,h⟩

end BK9.Reverse
