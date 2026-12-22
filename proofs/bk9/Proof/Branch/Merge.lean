import Branch.Fork

/-! Delete the triangle and identify its two common neighbours. The ident and sig facts are from A-021. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem valid : WF J := by
  intro g hg
  obtain ⟨e,he,_,rfl⟩ := mem_ident.mp hg
  by_cases d : x ∈ e ∧ y ∈ e
  · by_contra! s
    have t : e ⊆ {x,y} := by
      intro u hu
      by_cases m : u = y
      · simp [m]
      have l : u ∈ sig x y e := by
        rw [sig_of_mem d.2]
        exact mem_insert_of_mem (mem_erase.mpr ⟨m,hu⟩)
      exact mem_insert.mpr (Or.inl (card_le_one.mp (by omega : (sig x y e).card ≤ 1)
        _ l _ (p_mem_sig.mpr (Or.inl d.1))))
    have eq := eq_of_subset_of_card_le t (by rw [card_pair f.ne]; exact f.M.wf e he)
    exact f.miss (eq ▸ he)
  rw [card_sig d]
  exact f.M.wf e he

theorem lift {F : Finset (Finset V)} (sub : F ⊆ E) {g : V → ℕ} (lt : ∀ v, g v < 5)
    (ok : ∀ e ∈ F, Disjoint e T → ∃ u ∈ sig x y e, ∃ v ∈ sig x y e, g u ≠ g v) :
    HCol F 5 := by
  let d (i) := if i = y then g x else g i
  refine fill f.M sub f.sz (P := {x,y}) ?_ ?_ f.rem f.low (c := d) ?_ ?_ ?_
  · exact disjoint_right.mpr fun u m => by
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl | rfl
      · exact f.nx
      exact f.ny
  · intro u m v n ne
    simp only [mem_union,mem_insert,mem_singleton] at n
    rcases n with n|rfl|rfl
    · exact f.cl _ m _ n ne
    · exact (f.ex _ m).2
    exact (f.ey _ m).2
  · intro i
    unfold d
    split <;> apply lt
  · rw [card_pair f.ne]
    simp [d,f.ne]
  · intro e he hd
    have back (i) (m : i ∈ sig x y e) : ∃ j ∈ e, d j = g i := by
      by_cases n : y ∈ e
      · rw [sig_of_mem n] at m
        rcases mem_insert.mp m with rfl|m
        · exact ⟨y,n,by simp [d]⟩
        exact ⟨i,(mem_erase.mp m).2,by simp [d,(mem_erase.mp m).1]⟩
      rw [sig_of_notMem n] at m
      exact ⟨i,m,by simp [d,show i ≠ y from fun h => n (h ▸ m)]⟩
    obtain ⟨u,hu,v,hv,l⟩ := ok e he hd
    obtain ⟨a,ha,ia⟩ := back _ hu
    obtain ⟨b,hb,ib⟩ := back _ hv
    exact ⟨a,ha,b,hb,by rwa [ia,ib]⟩

theorem noncol : ¬ HCol J 5 := by
  rintro ⟨g,lt,ok⟩
  exact f.M.ncol (f.lift Subset.rfl lt fun _ he hd => ok _ (sig_mem_ident he hd))

theorem rx : Rem J 5 x := by
  obtain ⟨u,m,_⟩ := f.low
  apply (f.rem u m).mono
  intro e he
  obtain ⟨p,q⟩ := mem_del.mp he
  obtain ⟨a,b,_⟩ := mem_of_mem_ident p q
  exact mem_del.mpr ⟨a,fun h => disjoint_left.mp b h m⟩

theorem back (r : Rem J 5 w) (n : w ≠ x) : Rem E 5 w ∧ w ∉ T ∧ w ≠ y := by
  have l := le_hdeg_of_rem f.valid f.noncol r
  obtain ⟨e,m,u⟩ := mem_verts.mp (hdeg_pos_iff.mp (show 0 < hdeg J w by omega))
  obtain ⟨a,b⟩ := notMem_of_mem_ident f.nx f.ne m u
  refine ⟨?_,a,b⟩
  obtain ⟨g,lt,ok⟩ := r
  refine f.lift (filter_subset _ _) lt fun e he d => ?_
  obtain ⟨k,s⟩ := mem_del.mp he
  exact ok _ (mem_del.mpr ⟨sig_mem_ident k d,fun h => s ((mem_sig_of_ne n b).mp h)⟩)

theorem hi (r : High J w) : High E w := by
  by_cases n : w = x
  · subst w
    exact f.hx
  obtain ⟨p,_,q⟩ := f.back r.1 n
  have a := hdeg_ident_le (E := E) (L := T) n q
  have b := f.M.deg6 _ p
  have := r.2
  exact ⟨p,by omega⟩

theorem smaller : (verts J).card < (verts E).card := by
  obtain ⟨t,ht,_⟩ := f.low
  have e := (f.ex _ ht).2
  have tx : t ∈ verts E := mem_verts.mpr ⟨_,e,by simp⟩
  refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem tx)
  intro v hv
  obtain ⟨g,m,n⟩ := mem_verts.mp hv
  refine mem_erase.mpr ⟨fun eq => (notMem_of_mem_ident f.nx f.ne m n).1 (eq ▸ ht),?_⟩
  obtain ⟨u,k,_,rfl⟩ := mem_ident.mp m
  rcases mem_insert.mp (sig_subset n) with rfl|a
  · exact mem_verts.mpr ⟨_,e,by simp⟩
  exact mem_verts.mpr ⟨_,k,a⟩

def extAt (E : Finset (Finset V)) (T : Finset V) (x : V) :=
  E.filter fun e => x ∈ e ∧ Disjoint e T

theorem charge : hdeg J x + (extAt E T x ∩ extAt E T y).card ≤ 6 := by
  have p := card_avoid_add_le f.nx (fun _ l => (f.ex _ l).symm.2)
  have q := card_avoid_add_le f.ny (fun _ l => (f.ey _ l).symm.2)
  rw [f.sz,f.hx.2] at p
  rw [f.sz,f.hy.2] at q
  have s : ((J).filter fun e => x ∈ e) ⊆ (extAt E T x ∪ extAt E T y).image (sig x y) := by
    intro e he
    obtain ⟨m,n⟩ := mem_filter.mp he
    obtain ⟨a,b,d,rfl⟩ := mem_ident.mp m
    refine mem_image.mpr ⟨a,?_,rfl⟩
    rcases p_mem_sig.mp n with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨b,u,d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨b,u,d⟩)
  have := (card_le_card s).trans card_image_le
  have := card_union_add_card_inter (extAt E T x) (extAt E T y)
  unfold extAt at *
  unfold hdeg
  omega

theorem bound : Bound J := by
  refine ⟨f.valid,f.noncol,⟨x,f.rx⟩,?_⟩
  intro w r
  by_cases n : w = x
  · subst w
    exact le_trans (Nat.le_add_right _ _) f.charge
  obtain ⟨m,_,p⟩ := f.back r n
  exact (hdeg_ident_le n p).trans (f.M.deg6 _ m)

end Fork
end BK9.Branch
