import AgreementCriterion
import TriPalette

/-! An odd change on three lists finds a triangle. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T A B : Finset V} {x y z : V} {L M : V → Finset ℕ}

namespace Column
def bit (L M : V → Finset ℕ) (c : ℕ) (i : V) : ℕ :=
  if (c ∈ L i ↔ c ∈ M i) then 0 else 1

def count (T : Finset V) (L M : V → Finset ℕ) (c : ℕ) :=
  ∑ i ∈ T, bit L M c i

structure Stuck (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (L : V → Finset ℕ) : Prop where
  room : ∀ i ∈ T, degIn G T i ≤ #(L i)
  no : ¬ ListCol G T L

theorem Stuck.side (s : Stuck G T L) (p : SplitAt G T A B z) (conn : ConnOn G T) :
    Stuck G A (restrictAt G A L z) :=
  ⟨(exactSplit p conn s.room s.no).2,fails p.mem⟩

theorem Stuck.value (s : Stuck G T L) (i : V) (conn : ConnOn G T)
    (m : i ∈ T) : #(L i) = degIn G T i :=
  le_antisymm (le_of_not_gt fun h => s.no (listCol_of_surplus conn s.room m h)) (s.room _ m)

theorem split (p : SplitAt G T A B z) (conn : ConnOn G T)
    (s : Stuck G T L) (t : Stuck G T M) (c : ℕ) :
    let n := count T L M c
    let a := count A (restrictAt G A L z) (restrictAt G A M z) c
    let b := count B (restrictAt G B L z) (restrictAt G B M z) c
    a ≤ n + 1 ∧ b ≤ n + 1 ∧ (a + b = n ∨ a + b = n + 2) := by
  have one (D : Finset V) (m : z ∈ D) :
      count D (restrictAt G D L z) (restrictAt G D M z) c =
        bit (restrictAt G D L z) (restrictAt G D M z) c z +
        ∑ i ∈ D.erase z, bit L M c i := by
    rw [count,← add_sum_erase _ _ m]
    congr 1
    exact sum_congr rfl fun i k => by simp [bit,restrictAt,(mem_erase.mp k).1]
  have eq := sum_union_inter (s₁ := A) (s₂ := B) (f := bit L M c)
  rw [p.join,p.meet,sum_singleton,← add_sum_erase A _ p.mem,← add_sum_erase B _ p.rev.mem] at eq
  have dis : c ∈ blocked G A L z → c ∉ blocked G B L z := fun h => Finset.disjoint_left.mp (exactSplit p conn s.room s.no).1 h
  have dis' : c ∈ blocked G A M z → c ∉ blocked G B M z := fun h => Finset.disjoint_left.mp (exactSplit p conn t.room t.no).1 h
  have mid :
      let a := bit (restrictAt G A L z) (restrictAt G A M z) c z
      let b := bit (restrictAt G B L z) (restrictAt G B M z) c z
      a ≤ 1 ∧ b ≤ 1 ∧ (a+b = bit L M c z ∨ a+b = bit L M c z + 2) := by
    simp only [bit,restrictAt,update_self,← partition p s.no,← partition p t.no,mem_union]
    split_ifs <;> grind
  dsimp only at mid ⊢
  rw [one A p.mem,one B p.rev.mem]
  unfold count
  omega


theorem sharp [Fintype V] (s : Stuck G T L) (t : Stuck G T M) (conn : ConnOn G T)
    (c : ℕ) (odd : count T L M c = 1 ∨ count T L M c = 3) :
    count T L M c = 3 ∧ ∃ D ⊆ T, D.card = 3 ∧ CliqueOn G D := by
  induction T using Finset.strongInduction generalizing L M with
  | H T ih =>
    have ne : T.Nonempty := by
      by_contra! e
      simp [e,count] at odd
    by_cases two : TwoConnOn G T
    · obtain ⟨i,m⟩ := id ne
      obtain ⟨U,u⟩ := lists_equal two ne s.room s.no
      obtain ⟨W,w⟩ := lists_equal two ne t.room t.no
      have eq : count T L M c = T.card * (if (c ∈ U ↔ c ∈ W) then 0 else 1) := by
        unfold count
        rw [sum_congr rfl (g := fun _ => if (c ∈ U ↔ c ∈ W) then (0 : ℕ) else 1)
          (fun j n => by simp [bit,(u j n).1,(w j n).1]),sum_const,smul_eq_mul]
      rw [eq] at odd ⊢
      split at odd
      · simp at odd
      rename_i changeBit
      simp only [ite_eq_right changeBit,mul_one] at odd ⊢
      rcases odd with single|size
      · have d : degIn G T i = 0 := by
          obtain ⟨j,g⟩ := card_eq_one.mp single
          rw [g,mem_singleton] at m
          simp [degIn,anchors,g,m]
        have a : U = ∅ := card_eq_zero.mp ((u i m).2.symm.trans d)
        have b : W = ∅ := card_eq_zero.mp ((w i m).2.symm.trans d)
        subst U W
        exact (changeBit Iff.rfl).elim
      refine ⟨size,T,Finset.Subset.refl _,size,?_⟩
      intro a ma b mb ab
      obtain ⟨j,n,no⟩ := exists_mem_notMem_of_card_lt_card
        ((card_pair ab).trans_lt (show 2 < T.card by omega))
      simp only [mem_insert,mem_singleton,not_or] at no
      have am := mem_erase.mpr ⟨Ne.symm no.1,ma⟩
      have bm := mem_erase.mpr ⟨Ne.symm no.2,mb⟩
      obtain ⟨r,u,v,l,k,e⟩ := exists_crossing (two.2 j n)
        (singleton_subset_iff.mpr am) (singleton_nonempty _) bm (by simp [ab.symm])
      have vv : v = b := by
        have all : ({a,b} : Finset V) = T.erase j :=
          eq_of_subset_of_card_le (insert_subset am (singleton_subset_iff.mpr bm))
            (by rw [card_pair ab,card_erase_of_mem n,size])
        rw [← all] at l
        simp at l k
        tauto
      rwa [mem_singleton.mp u,vv] at e
    have ex : ¬∀ v ∈ T, ConnOn G (T.erase v) := fun a => two ⟨conn,a⟩
    unfold ConnOn at ex
    push Not at ex
    obtain ⟨v,m,x,a,y,b,d⟩ := ex
    have p := cutAt (G := G) m a
    have l : insert v (region G (T.erase v) x) ⊂ T := by
      refine ⟨p.sub,fun k => d (inRegion.mp ?_)⟩
      exact (mem_insert.mp (k (mem_erase.mp b).2)).resolve_left (mem_erase.mp b).1
    have r : T \ region G (T.erase v) x ⊂ T :=
      ⟨p.rev.sub,fun k => (mem_sdiff.mp (k (mem_erase.mp a).2)).2 (inRegion.mpr .refl)⟩
    have q := split p conn s t c
    dsimp only at q
    let A := insert v (region G (T.erase v) x)
    by_cases leftOdd : count A (restrictAt G A L v) (restrictAt G A M v) c = 1 ∨
        count A (restrictAt G A L v) (restrictAt G A M v) c = 3
    · obtain ⟨n,D,k,sz,cl⟩ := ih _ l (s.side p conn) (t.side p conn) (p.conn conn) leftOdd
      exact ⟨by omega,D,k.trans l.1,sz,cl⟩
    let B := T \ region G (T.erase v) x
    have rightOdd : count B (restrictAt G B L v) (restrictAt G B M v) c = 1 ∨
        count B (restrictAt G B L v) (restrictAt G B M v) c = 3 := by
      dsimp only [A] at leftOdd
      dsimp only [B]
      omega
    obtain ⟨n,D,k,sz,cl⟩ := ih _ r (s.side p.rev conn) (t.side p.rev conn) (p.rev.conn conn) rightOdd
    exact ⟨by omega,D,k.trans r.1,sz,cl⟩

theorem three [Fintype V] (s : Stuck G T L) (t : Stuck G T M) (conn : ConnOn G T)
    (c : ℕ) (odd : count T L M c = 1 ∨ count T L M c = 3) :
    ∃ D ⊆ T, D.card = 3 ∧ CliqueOn G D := by
  exact (sharp s t conn c odd).2

end Column


open Column
theorem connectedThree (conn : ConnOn G T) (d : 3 ≤ degIn G T x) :
    ∃ A ⊆ T, ConnOn G A ∧ degIn G A x = 3 := by
  have grow (n : ℕ) (U : Finset V) (sub : U ⊆ T) (ne : U.Nonempty)
      (cn : ConnOn G U) (k : degIn G U x ≤ 3) (size : T.card < U.card + n) :
      ∃ A ⊆ T, ConnOn G A ∧ degIn G A x = 3 := by
    induction n generalizing U with
    | zero => have := card_le_card sub; omega
    | succ n ih =>
      by_cases full : degIn G U x = 3
      · exact ⟨U,sub,cn,full⟩
      obtain ⟨w,m,o⟩ : ∃ w ∈ T, w ∉ U := by
        by_contra! no
        have := degIn_mono (G := G) (show T ⊆ U from fun i l => no i l) x
        omega
      obtain ⟨i,im,j,jm,jn,e⟩ := exists_crossing conn sub ne m o
      have l : anchors G (insert j U) x ⊆ insert j (anchors G U x) := by
        intro v a
        obtain ⟨b,c⟩ := mem_anchors.mp a
        rcases mem_insert.mp b with rfl|t
        · exact mem_insert_self ..
        exact mem_insert_of_mem (mem_anchors.mpr ⟨t,c⟩)
      have t : degIn G (insert j U) x ≤ degIn G U x + 1 :=
        (card_le_card l).trans (card_insert_le ..)
      refine ih (insert j U) (insert_subset jm sub) ⟨j,mem_insert_self ..⟩ ?_ (by omega)
        (by rw [card_insert_of_notMem jn]; omega)
      apply connOn_of_root (mem_insert_of_mem im)
      intro v a
      rcases mem_insert.mp a with rfl|r
      · exact .single ⟨e,mem_insert_self ..⟩
      exact Reach.mono (cn i im v r) (subset_insert ..)
  obtain ⟨i,m,_⟩ := degIn_pos_iff.mp (show 0 < degIn G T x by omega)
  refine grow (T.card+1) {i} (singleton_subset_iff.mpr m) (singleton_nonempty _) ?_ ?_ (by omega)
  · intro a u b v
    rw [mem_singleton.mp u,mem_singleton.mp v]
  exact (card_le_card (show anchors G {i} x ⊆ {i} from filter_subset ..)).trans (by simp)



theorem insertDegree (o : x ∉ T) (i : V) :
    degIn G (insert x T) i = degIn G T i + if G.Adj i x then 1 else 0 := by
  have h := degIn_union (G := G) (show Disjoint T {x} by simp [o]) i
  rw [union_comm,singleton_union] at h
  rw [h]
  simp only [degIn,anchors,card_filter,sum_singleton]

/-- A vertex with just two colors and three neighbors in a connected
degree-list graph can fail only over a triangle. -/
theorem twoChoices [Fintype V] (conn : ConnOn G T) (o : x ∉ T) (d : degIn G T x = 3)
    (room : ∀ i ∈ T, degIn G (insert x T) i ≤ #(L i)) (two : 2 ≤ #(L x))
    (no : ¬ ListCol G (insert x T) L) : ∃ D ⊆ T, D.card = 3 ∧ CliqueOn G D := by
  let F (c : ℕ) := GallaiForest.left G (insert x T) T L (fun _ => c)
  have sub : T ⊆ insert x T := subset_insert ..
  have diff : insert x T \ T = {x} := by ext; simp; grind
  have bad (c) (m : c ∈ L x) : Stuck G T (F c) := by
    refine ⟨fun i n => card_left sub _ (room i n),fun l => no (glue ?_ ?_ l)⟩
    · rw [diff]; simpa
    rw [diff]; simp
  obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp two
  have delta : count T (F a) (F b) a = degIn G T x := by
    unfold count degIn anchors
    rw [card_filter]
    apply sum_congr rfl
    intro i n
    by_cases e : G.Adj x i
    · have one : anchors G {x} i = {x} := by
        exact eq_of_subset_of_card_le (filter_subset ..) (card_le_card (singleton_subset_iff.mpr
          (mem_anchors.mpr ⟨mem_singleton_self x,e.symm⟩)))
      have fa : F a i = L i \ {a} := by simp [F,GallaiForest.left,diff,one]
      have fb : F b i = L i \ {b} := by simp [F,GallaiForest.left,diff,one]
      have u : a ∈ L i := by
        by_contra lack
        have eq : L i \ {a} = L i := by ext; simp; grind
        have k := (bad a ma).value i conn n
        rw [fa,eq] at k
        have h := room i n
        rw [insertDegree o,ite_eq_left e.symm] at h
        omega
      simp [bit,fa,fb,e,ne,u]
    have r : ¬ G.Adj i x := fun g => e g.symm
    simp [F,bit,GallaiForest.left,diff,anchors,e,r]
  exact three (bad a ma) (bad b mb) conn a (.inr (delta.trans d))

/-- One vertex may be one color short of its degree. Only the graph
remaining after deleting that vertex needs to be triangle-free. -/
theorem oneShort [Fintype V] (conn : ConnOn G T) (o : x ∉ T) (d : 3 ≤ degIn G T x)
    (room : ∀ i ∈ T, degIn G (insert x T) i ≤ #(L i))
    (short : degIn G T x ≤ #(L x) + 1)
    (no : ¬ ListCol G (insert x T) L) : ∃ D ⊆ T, D.card = 3 ∧ CliqueOn G D := by
  obtain ⟨A,sub,cn,deg⟩ := connectedThree conn d
  obtain ⟨i,m,_⟩ := degIn_pos_iff.mp (show 0 < degIn G A x by omega)
  obtain ⟨c,l,p⟩ := listCol_sdiff conn sub ⟨i,m⟩
    (L := L) (fun j n => (degIn_mono (subset_insert x T) j).trans (room j n))
  have inc : insert x A ⊆ insert x T := insert_subset_insert x sub
  let M := GallaiForest.left G (insert x T) (insert x A) L c
  have eq : insert x T \ insert x A = T \ A := by ext; simp; grind
  have bad : ¬ ListCol G (insert x A) M := fun k => no (glue (by rwa [eq]) (by rwa [eq]) k)
  have ax : x ∉ A := fun k => o (sub k)
  have few : 2 ≤ #(M x) := by
    have t := degIn_union (G := G) (disjoint_sdiff (s := A) (t := T)) x
    rw [union_sdiff_of_subset sub,deg] at t
    have b : #((anchors G (insert x T \ insert x A) x).image c) ≤ degIn G (T \ A) x := by
      rw [eq]; exact card_image_le
    apply le_trans _ (le_card_sdiff ..)
    omega
  obtain ⟨D,k,s,h⟩ := twoChoices cn ax deg
    (fun j n => card_left inc c (room j (sub n))) few bad
  exact ⟨D,k.trans sub,s,h⟩

theorem contactTriangle [Fintype V] {k : ℕ} (crit : Crit G k S)
    (low : T ⊆ lowPart G k S) (conn : ConnOn G T) (m : x ∈ S \ T)
    (cap : degIn G S x ≤ k + 1) (d : 3 ≤ degIn G T x) :
    ∃ D ⊆ T, D.card = 3 ∧ CliqueOn G D := by
  by_contra no
  have sub : insert x T ⊆ S := insert_subset (mem_sdiff.mp m).1 (low.trans (filter_subset ..))
  apply crit.no_choosable sub ⟨x,mem_insert_self ..⟩
  intro L room
  have sum (i) := degIn_union (G := G) (disjoint_sdiff (s := insert x T) (t := S)) i
  simp only [union_sdiff_of_subset sub] at sum
  by_contra bad
  apply no
  apply oneShort conn (mem_sdiff.mp m).2 d _ _ bad
  · intro i n
    have := (mem_filter.mp (low n)).2
    have := sum i
    have := room i (mem_insert_of_mem n)
    omega
  have a := sum x
  rw [insertDegree (mem_sdiff.mp m).2] at a
  have := room x (mem_insert_self ..)
  omega

end BK9.V3.Agreement
