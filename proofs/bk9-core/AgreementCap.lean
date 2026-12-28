import AgreementDirect

/-! The entire neighborhood on a connected low shore with three or more contacts. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T U : Finset V} {x i j : V}

omit [Fintype V] in
theorem Least.noFive (h : Least G S) (sub : T ⊆ S) (sz : T.card = 5) (cl : CliqueOn G T) :
    False := by
  have := h.crit.five_eq sub sz cl
  subst T
  exact h.non (.five sz cl)

omit [Fintype V] [DecidableRel G.Adj] in
theorem twoRemovable (cn : ConnOn G T) (sz : 1 < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ ConnOn G (T.erase i) ∧ ConnOn G (T.erase j) := by
  by_cases b : TwoConnOn G T
  · obtain ⟨i,m⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨j,n,d⟩ := exists_mem_ne sz i
    exact ⟨i,m,j,n,d.symm,b.2 _ m,b.2 _ n⟩
  obtain ⟨A,x,B,y,p,q,r⟩ := exists_two_endBlocks cn b
  obtain ⟨i,m,d⟩ := exists_mem_ne p.two_le x
  obtain ⟨j,n,e⟩ := exists_mem_ne q.two_le y
  exact ⟨i,p.subset m,j,q.subset n,(r i m d j n e).1,
    removable cn p (mem_erase.mpr ⟨d,m⟩),removable cn q (mem_erase.mpr ⟨e,n⟩)⟩

theorem Least.capContacts (h : Least G S) (low : U ⊆ lowPart G 4 S)
    (cn : ConnOn G U) (sx : x ∈ S \ U) : degIn G U x ≤ 3 := by
  classical
  by_contra! many
  let F := U.powerset.filter fun T => ConnOn G T ∧ 3 < degIn G T x
  obtain ⟨T,m,best⟩ := exists_min_image F Finset.card
    (show F.Nonempty from ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,cn,many⟩⟩)
  obtain ⟨s,c,k⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  let D := anchors G T x
  have ds : D ⊆ T := filter_subset ..
  have ts := sub.trans (low.trans (filter_subset ..))
  have big : 3 < D.card := k
  obtain ⟨i,mi,j,mj,ij,ci,cj⟩ := twoRemovable c
    (lt_of_lt_of_le (show 1 < D.card by omega) (card_le_card ds))
  have omitOne {v} (mv : v ∈ T) (cv : ConnOn G (T.erase v)) :
      v ∈ D ∧ (D.erase v).card = 3 ∧ CliqueOn G (D.erase v) := by
    have u := (erase_subset v T).trans sub
    have le : degIn G (T.erase v) x ≤ 3 := le_of_not_gt fun gt =>
      (card_erase_lt_of_mem mv).not_ge (best _ (mem_filter.mpr ⟨mem_powerset.mpr u,cv,gt⟩))
    have eq : anchors G (T.erase v) x = D.erase v := by
      ext; simp only [D,mem_anchors,mem_erase]; tauto
    have sz : degIn G (T.erase v) x = 3 := by
      have := degIn_le_erase (G := G) T v x
      omega
    obtain ⟨A,a,b,g,l⟩ := h.threeContacts (u.trans low) cv
      (mem_sdiff.mpr ⟨(mem_sdiff.mp sx).1,fun n => (mem_sdiff.mp sx).2 (u n)⟩) sz.ge
    have f : A = anchors G (T.erase v) x := eq_of_subset_of_card_le
      (fun w n => mem_anchors.mpr ⟨a n,l _ n⟩) (sz.trans b.symm).le
    rw [eq] at f
    subst A
    exact ⟨by by_contra no; rw [erase_eq_of_notMem no] at b; omega,b,g⟩
  obtain ⟨a,sz,l⟩ := omitOne mi ci
  obtain ⟨b,_,r⟩ := omitOne mj cj
  let E := (D.erase i).erase j
  have em {w} (n : w ∈ E) := mem_erase.mp (mem_erase.mp n).2
  have link {w} (n : w ∈ D) := (mem_anchors.mp n).2
  have xo : x ∉ E := fun n => (link (em n).2).ne rfl
  have size : #(insert x E) = 3 := by
    unfold E at *
    rw [card_insert_of_notMem xo,card_erase_of_mem (mem_erase.mpr ⟨ij.symm,b⟩),sz]
  have cl := extend_clique (show CliqueOn G E from fun _ n _ t d =>
    l _ (mem_erase.mp n).2 _ (mem_erase.mp t).2 d) (x := x) (fun _ n => link (em n).2)
  have il : ∀ w ∈ insert x E, G.Adj i w := by
    simp only [Finset.forall_mem_insert]
    refine ⟨(link a).symm,fun w n => ?_⟩
    exact r i (mem_erase.mpr ⟨ij,a⟩) w
      (mem_erase.mpr ⟨(mem_erase.mp n).1,(em n).2⟩) (em n).1.symm
  have jl : ∀ w ∈ insert x E, G.Adj j w := by
    simp only [Finset.forall_mem_insert]
    refine ⟨(link b).symm,fun w n => ?_⟩
    exact l j (mem_erase.mpr ⟨ij.symm,b⟩) w (mem_erase.mp n).2 (mem_erase.mp n).1.symm
  have xs := insert_subset (mem_sdiff.mp sx).1 (show E ⊆ S from fun _ n => ts (ds (em n).2))
  by_cases e : G.Adj i j
  · have oi : i ∉ insert x E := fun n => (il i n).ne rfl
    have oj : j ∉ insert x E := fun n => (jl j n).ne rfl
    exact h.noFive (insert_subset (ts mi) (insert_subset (ts mj) xs))
      (by rw [card_insert_of_notMem (by simp [ij,oi]),card_insert_of_notMem oj,size])
      (extend_clique (extend_clique cl jl) (by simpa only [Finset.forall_mem_insert] using And.intro e il))
  exact h.noDiamond ⟨xs,size,ts mi,ts mj,ij,e,il,jl⟩ cl

theorem Least.contactClique (h : Least G S) (low : U ⊆ lowPart G 4 S)
    (cn : ConnOn G U) (sx : x ∈ S \ U) (dx : 3 ≤ degIn G U x) :
    degIn G U x = 3 ∧ CliqueOn G (anchors G U x) := by
  have eq := (h.capContacts low cn sx).antisymm dx
  obtain ⟨A,s,k,l,b⟩ := h.threeContacts low cn sx dx
  have same : A = anchors G U x := eq_of_subset_of_card_le
    (fun w m => mem_anchors.mpr ⟨s m,b _ m⟩) (eq.trans k.symm).le
  exact ⟨eq,same ▸ l⟩
end BK9.V3.Agreement
