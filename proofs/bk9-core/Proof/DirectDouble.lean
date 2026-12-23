import DirectReserve

/-! # XIV §4. Two basic prescriptions and up to two old stars. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {R D A B X Y : Finset V} {s v t u : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem singleton_batch (sv : s ≠ v) : Batch ({({s,v} : Finset V)} : Finset (Finset V)) := by
  refine ⟨singleton_nonempty _,by simp,?_,?_⟩
  · intro X i; rw [mem_singleton.mp i,card_pair sv]
  · intro X i Y j ne; exact (ne ((mem_singleton.mp i).trans (mem_singleton.mp j).symm)).elim

omit [Fintype V] in
theorem Free.pair {c : V → ℕ} {d : Finset V → ℕ}
    (h : Free G R {{s,v}} c d) (g : Good G c R)
    (so : s ∉ R) (vo : v ∉ R) (sv : s ≠ v) (e : ¬G.Adj s v) :
    ∃ f, (∀ x ∈ R, f x = c x) ∧ Good G f (R ∪ {s,v}) ∧ f s = f v ∧
      Writes R (R ∪ {s,v}) {{s,v}} f d := by
  obtain ⟨a,b⟩ := h _ (mem_singleton_self _)
  have free (x) (i : x ∈ ({s,v} : Finset V)) : d {s,v} ∉ seen G c R x := by
    intro bad
    obtain ⟨y,j,k,l⟩ := mem_seen.mp bad
    exact b x i y j k l.symm
  obtain ⟨f,old,ok,fs,fv⟩ := colour_pair g so vo sv e a
    (free _ (mem_insert_self ..)) (free v (by simp))
  refine ⟨f,old,ok,fs.trans fv.symm,?_⟩
  intro x i j
  have l := (mem_union.mp i).resolve_left j
  refine ⟨_,mem_singleton_self _,l,?_⟩
  simp only [mem_insert,mem_singleton] at l
  rcases l with rfl|rfl
  · exact fs
  exact fv

theorem Stars.double [DecidableRel H.Adj] (p : Stars G H D) (m : Minimum G) (gh : G ≤ H)
    (sv : s ≠ v) (tu : t ≠ u) (e : ¬ G.Adj s v) (h : ¬ G.Adj t u)
    (dis : Disjoint ({s,v} : Finset V) {t,u})
    (l : Disjoint R {s,v}) (r : Disjoint R {t,u})
    (cs : degIn G (R ∪ {t,u}) s ≤ 4) (cv : degIn G (R ∪ {t,u}) v ≤ 5)
    (ct : degIn G (R ∪ {s,v}) t ≤ 4) (cu : degIn G (R ∪ {s,v}) u ≤ 5)
    (old : ∀ x ∈ R, degIn H R x + degIn G ({s,v} ∪ {t,u}) x ≤ 9)
    (sparse : (nb G R {s,v} ∩ D).card ≤ 1 ∧ (nb G R {t,u} ∩ D).card ≤ 1 ∧
      ∀ x ∈ D, x ∈ nb G R {s,v} → x ∈ nb G R {t,u} → False) :
    ∃ c, Good G c (R ∪ {s,v} ∪ {t,u}) ∧ Good H c R ∧ c s = c v ∧ c t = c u := by
  classical
  let U : Finset (Finset V) := {{s,v}}
  let W : Finset (Finset V) := {{t,u}}
  have one : rows U = {s,v} := by simp [rows,U]
  have two : rows W = {t,u} := by simp [rows,W]
  have a : Batch U := singleton_batch sv
  have b : Batch W := singleton_batch tu
  have ab : Disjoint (rows U) (rows W) := by rw [one,two]; exact dis
  have lc : ∀ X ∈ U, (nb G (R ∪ rows W) X).card ≤ 9 := by
    intro X i
    rw [mem_singleton.mp i,two]
    exact nb_pair_le.trans (by omega)
  have rc : ∀ X ∈ W, (nb G (R ∪ rows U) X).card + false.toNat ≤ 9 := by
    intro X i
    rw [mem_singleton.mp i,one]
    change (nb G (R ∪ {s,v}) {t,u}).card + 0 ≤ 9
    rw [add_zero]
    exact nb_pair_le.trans (by omega)
  have du : Disjoint R (rows U) := by rw [one]; exact l
  have dw : Disjoint R (rows W) := by rw [two]; exact r
  have req : Both G H R U W false := by
    apply Requests.both (a.separate ab)
    refine prescribe m (a.apart_union b ab) ?_ ?_ (a.budget b ab du dw lc rc) ?_
    · have le := card_le_univ (R ∪ (rows U ∪ rows W))
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨du,dw⟩),
        card_union_of_disjoint ab,one,two,card_pair sv,card_pair tu] at le
      rw [card_union_of_disjoint (a.separate ab)]
      simp only [U,W,card_singleton]; omega
    · intro x i
      change degIn H R x + degIn G (rows (U ∪ W)) x ≤ 9
      unfold rows
      simp only [union_biUnion,U,W,Finset.singleton_biUnion,id_eq]
      exact old _ i
    · intro K _ L sub n cl _ cover
      have only : ∀ X ∈ L, X = {s,v} ∨ X = {t,u} := by
        intro X i
        simpa [U,W] using sub i
      rcases L.eq_empty_or_nonempty with rfl|⟨X,i⟩
      · rw [card_empty,add_zero] at n
        exact p.no_nine m n cl
      have inc : (K ∩ D).card ≤ 1 := by
        have sub' := inter_subset_inter (cover _ i) (Subset.refl D)
        rcases only _ i with rfl|rfl
        · exact (card_le_card sub').trans sparse.1
        · exact (card_le_card sub').trans sparse.2.1
      have big : 7 ≤ (K \ D).card := by
        have cnt := card_sdiff_add_card_inter K D
        by_cases k : 1 < L.card
        · have eq : L = {{s,v},{t,u}} := eq_of_subset_of_card_le
            (fun _ j => by simpa using only _ j) (card_le_two.trans k)
          have em : K ∩ D = ∅ := by
            apply eq_empty_of_forall_notMem
            intro x j
            obtain ⟨j,l⟩ := mem_inter.mp j
            exact sparse.2.2 _ l (cover _ (by simp [eq]) j) (cover _ (by simp [eq]) j)
          rw [em,card_empty] at cnt
          have ll : L.card ≤ 2 := eq ▸ card_le_two
          omega
        omega
      rcases only _ i with rfl|rfl
      · exact no_seven_cover m ((degIn_mono subset_union_left s).trans (cs.trans (by decide)))
          ((degIn_mono subset_union_left v).trans cv)
          (sdiff_subset.trans (cover _ i)) big (p.residual cl)
      · exact no_seven_cover m ((degIn_mono subset_union_left t).trans (ct.trans (by decide)))
          ((degIn_mono subset_union_left u).trans cu)
          (sdiff_subset.trans (cover _ i)) big (p.residual cl)
  obtain ⟨c,d,g,free,next,_⟩ := req
  have good : Good G c R := ⟨g.1,fun _ i _ j e => g.2 _ i _ j (gh e)⟩
  obtain ⟨f,k,ok,z,wr⟩ := Free.pair free good (disjoint_right.mp l (by simp))
    (disjoint_right.mp l (by simp)) sv e
  have dr := disjoint_union_left.mpr ⟨r,dis⟩
  obtain ⟨w,k',ok',z',_⟩ := Free.pair (next _ _ k wr) ok (disjoint_right.mp dr (by simp))
    (disjoint_right.mp dr (by simp)) tu h
  have eq (x) (i : x ∈ R) := (k' _ (mem_union_left _ i)).trans (k _ i)
  exact ⟨w,ok',⟨fun _ i => by rw [eq _ i]; exact g.1 _ i,
    fun _ i _ j e => by rw [eq _ i,eq _ j]; exact g.2 _ i _ j e⟩,
    by rw [k' s (by simp),k' v (by simp),z],z'⟩

end BK9.V3.Direct
