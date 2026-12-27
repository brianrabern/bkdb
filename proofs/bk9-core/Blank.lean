import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Basic

/-! Brooks via one blank, for k ≥ 3. No graph structure theorems.
See docs/BLANK.md. All moves take place in a finite induced set H. -/
namespace Blank
open SimpleGraph Finset Relation

variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {k : ℕ}
  {x y z v u : V} {c : V → Fin k}

def Proper (G : SimpleGraph V) (H : Finset V) (c : V → Fin k) :=
  ∀ a ∈ H, ∀ b ∈ H, G.Adj a b → c a ≠ c b

def Hole (G : SimpleGraph V) (H : Finset V) (x : V) (c : V → Fin k) :=
  ∀ a ∈ H, a ≠ x → ∀ b ∈ H, b ≠ x → G.Adj a b → c a ≠ c b

variable [DecidableRel G.Adj] [DecidableEq V]

def N (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (x : V) :=
  H.filter (G.Adj x)

structure Locked (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (k : ℕ) : Prop where
  bad : ¬ ∃ c : V → Fin k, Proper G H c
  bound : ∀ x ∈ H, (N G H x).card ≤ k

omit [DecidableRel G.Adj] in
theorem place (h : Hole G H x c) (t : Fin k)
    (free : ∀ w ∈ H, G.Adj x w → t ≠ c w) :
    Proper G H (Function.update c x t) := by
  intro a ma b mb e
  by_cases p : a = x
  · subst a
    rw [Function.update_self,Function.update_of_ne e.ne.symm]
    exact free _ mb e
  by_cases q : b = x
  · subst b
    rw [Function.update_self,Function.update_of_ne e.ne]
    exact (free _ ma e.symm).symm
  rw [Function.update_of_ne p,Function.update_of_ne q]
  exact h _ ma p _ mb q e

theorem pass (h : Hole G H x c) (inj : Set.InjOn c (N G H x))
    (hy : y ∈ H) (e : G.Adj x y) :
    Hole G H y (Function.update c x (c y)) := by
  have neq (b) (m : b ∈ H) (n : b ≠ y) (p : G.Adj x b) : c b ≠ c y :=
    fun eq => n (inj (mem_filter.mpr ⟨m,p⟩) (mem_filter.mpr ⟨hy,e⟩) eq)
  intro a ma na b mb nb ab
  by_cases p : a = x
  · subst a
    rw [Function.update_self,Function.update_of_ne ab.ne.symm]
    exact (neq _ mb nb ab).symm
  by_cases q : b = x
  · subst b
    rw [Function.update_self,Function.update_of_ne ab.ne]
    exact neq _ ma na ab.symm
  rw [Function.update_of_ne p,Function.update_of_ne q]
  exact h _ ma p _ mb q ab

variable (L : Locked G H k)
include L

/-- Every color appears exactly once at a blank. -/
theorem rainbow (hx : x ∈ H) (h : Hole G H x c) :
    (N G H x).card = k ∧ Set.InjOn c (N G H x) ∧ (N G H x).image c = univ := by
  have cover : (N G H x).image c = univ := by
    apply eq_univ_of_forall
    intro t
    by_contra miss
    apply L.bad
    exact ⟨_,place h t (fun w m e eq =>
      miss (mem_image.mpr ⟨w,mem_filter.mpr ⟨m,e⟩,eq.symm⟩))⟩
  have sz : ((N G H x).image c).card = k := by rw [cover,card_univ,Fintype.card_fin]
  have eq := le_antisymm (L.bound x hx) (sz ▸ (card_image_le (s := N G H x) (f := c)))
  exact ⟨eq,card_image_iff.mp (sz.trans eq.symm),cover⟩

theorem slide (h : Hole G H x c) (hx : x ∈ H) (hy : y ∈ H) (e : G.Adj x y) :
    Hole G H y (Function.update c x (c y)) := by
  exact pass h (rainbow L hx h).2.1 hy e

/-- Any family of positions closed under all slides in which the blank
always sees each label exactly once. No properness assumption. -/
structure Trap (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (H : Finset V) (Live : V → (V → Fin k) → Prop) : Prop where
  full : ∀ {x c}, x ∈ H → Live x c →
    (N G H x).card = k ∧ Set.InjOn c (N G H x) ∧ (N G H x).image c = univ
  move : ∀ {x y c}, Live x c → x ∈ H → y ∈ H → G.Adj x y →
    Live y (Function.update c x (c y))

theorem lockedTrap : Trap G H (fun x (c : V → Fin k) => Hole G H x c) :=
  ⟨fun _ h => rainbow L ‹_› h,fun h => slide L h⟩

section
omit L
variable {Live : V → (V → Fin k) → Prop} (T : Trap G H Live)
include T

/-- Walk the blank inside S. The colors outside S stay fixed. -/
theorem walk {S : Set V} (sub : S ⊆ ↑H) (h : Live v c) (m : v ∈ S)
    (path : ReflTransGen (fun a b => G.Adj a b ∧ b ∈ S) v u) :
    ∃ d, Live u d ∧ ∀ i ∉ S, d i = c i := by
  induction path with
  | refl => exact ⟨c,h,fun _ _ => rfl⟩
  | @tail a b prev step ih =>
    obtain ⟨d,hd,fix⟩ := ih
    have ma : a ∈ S := by
      cases prev with
      | refl => exact m
      | tail _ e => exact e.2
    refine ⟨_,T.move hd (sub ma) (sub step.2) step.1,?_⟩
    intro i mi
    rw [Function.update_of_ne (show i ≠ a by rintro rfl; contradiction),fix _ mi]

def outside (G : SimpleGraph V) (H : Finset V) (x : V) : Set V :=
  {a | a ∈ H ∧ a ≠ x ∧ ¬ G.Adj x a}

abbrev Via (G : SimpleGraph V) (H : Finset V) (x : V) :=
  ReflTransGen (fun a b => G.Adj a b ∧ b ∈ outside G H x)

/-- Enter the exterior at v from y and return through z. The first
color encountered outside is forced, for every state in the family. -/
theorem forced (h : Live x c) (hx : x ∈ H)
    (hy : y ∈ H) (xy : G.Adj x y) (hz : z ∈ H) (xz : G.Adj x z) (yz : y ≠ z)
    (mv : v ∈ outside G H x) (yv : G.Adj y v)
    (mu : u ∈ outside G H x) (zu : G.Adj z u)
    (path : Via G H x v u) : c v = c z := by
  have a := T.move h hx hy xy
  have b := T.move a hy mv.1 yv
  obtain ⟨d,hd,fix⟩ := walk T (S := outside G H x) (fun _ m => m.1) b mv path
  have e := T.move hd mu.1 hz zu.symm
  have f := T.move e hz hx xz.symm
  have changed : Function.update (Function.update d u (d z)) z
      (Function.update d u (d z) x) y = c v := by
    have yu : y ≠ u := by rintro rfl; exact mu.2.2 xy
    rw [Function.update_of_ne yz,Function.update_of_ne yu,fix _ (fun m => m.2.2 xy),
      Function.update_self,Function.update_of_ne mv.2.1]
  obtain ⟨w,mw,cw⟩ := mem_image.mp
    (show c v ∈ (N G H x).image c by rw [(T.full hx h).2.2]; exact mem_univ _)
  obtain ⟨hw,xw⟩ := mem_filter.mp mw
  have wy : w ≠ y := by
    rintro rfl
    have r := (T.full hy a).2.1 (mem_filter.mpr ⟨hx,xy.symm⟩)
      (mem_filter.mpr ⟨mv.1,yv⟩)
    apply mv.2.1
    apply Eq.symm
    apply r
    rw [Function.update_self,Function.update_of_ne mv.2.1,cw]
  by_cases wz : w = z
  · exact wz ▸ cw.symm
  have wu : w ≠ u := by rintro rfl; exact mu.2.2 xw
  exfalso
  apply wy
  apply (T.full hx f).2.1 mw (mem_filter.mpr ⟨hy,xy⟩)
  rw [changed,Function.update_of_ne wz,Function.update_of_ne wu,
    fix _ (fun m => m.2.2 xw),Function.update_of_ne wy,
    Function.update_of_ne xw.ne.symm,cw]

end

omit L [DecidableEq V] [DecidableRel G.Adj] in
/-- Permute a region, checking only the edges across its boundary. -/
theorem change (h : Hole G H x c) (S : Set V) (p : Equiv.Perm (Fin k))
    [DecidablePred (· ∈ S)]
    (safe : ∀ i ∈ S, i ∈ H → i ≠ x → ∀ j ∉ S, j ∈ H → j ≠ x →
      G.Adj i j → p (c i) ≠ c j) :
    Hole G H x (fun i => if i ∈ S then p (c i) else c i) := by
  intro i hi ni j hj nj e
  dsimp only
  split <;> split
  · exact p.injective.ne (h _ hi ni _ hj nj e)
  · exact safe _ ‹_› hi ni _ ‹_› hj nj e
  · exact (safe _ ‹_› hj nj _ ‹_› hi ni e.symm).symm
  · exact h _ hi ni _ hj nj e

omit L [DecidableEq V] [DecidableRel G.Adj] in
theorem via_end (p : Via G H x v u) (m : v ∈ outside G H x) :
    u ∈ outside G H x := by
  cases p with
  | refl => exact m
  | tail _ h => exact h.2

omit L [DecidableEq V] [DecidableRel G.Adj] in
theorem reverse (p : Via G H x v u) (m : v ∈ outside G H x) :
    Via G H x u v := by
  induction p with
  | refl => exact .refl
  | tail q e h => exact h.head ⟨e.1.symm,via_end q m⟩

/-- No neighbor of the blank can see outside its closed neighborhood. -/
theorem sealed (three : 3 ≤ k) (h : Hole G H x c) (hx : x ∈ H)
    (hy : y ∈ H) (xy : G.Adj x y) (mv : v ∈ outside G H x) (yv : G.Adj y v) :
    False := by
  classical
  let S : Set V := {i | Via G H x v i}
  have vs : v ∈ S := ReflTransGen.refl
  have out (i) (m : i ∈ S) : i ∈ outside G H x := via_end m mv
  have edge (i) (m : i ∈ S) (j) (n : j ∉ S) (hj : j ∈ H) (e : G.Adj i j) :
      G.Adj x j := by
    by_contra bad
    have ne : j ≠ x := by rintro rfl; exact (out i m).2.2 e.symm
    exact n ((show Via G H x v i from m).tail ⟨e,hj,ne,bad⟩)
  by_cases other : ∃ z ∈ H, z ≠ y ∧ G.Adj x z ∧ ∃ u ∈ S, G.Adj z u
  · obtain ⟨z,hz,zy,xz,u,us,zu⟩ := other
    have force {f : V → Fin k} (hf : Hole G H x f) : f v = f z :=
      forced (lockedTrap L) hf hx hy xy hz xz zy.symm mv yv (out u us) zu us
    have diff : c y ≠ c z := fun e => zy ((rainbow L hx h).2.1
      (mem_filter.mpr ⟨hz,xz⟩) (mem_filter.mpr ⟨hy,xy⟩) e.symm)
    obtain ⟨t,_,nt⟩ := exists_mem_notMem_of_card_lt_card
      (show ({c y,c z} : Finset (Fin k)).card < (univ : Finset (Fin k)).card by
        rw [card_univ,Fintype.card_fin,card_insert_of_notMem (by simp [diff]),card_singleton]
        omega)
    simp only [mem_insert,mem_singleton,not_or] at nt
    have safe : ∀ i ∈ S, i ∈ H → i ≠ x → ∀ j ∉ S, j ∈ H → j ≠ x →
        G.Adj i j → Equiv.swap (c z) t (c i) ≠ c j := by
      intro i m hi ni j n hj nj e
      have xj := edge i m j n hj e
      by_cases jy : j = y
      · subst j
        have via : Via G H x i u := (reverse m mv).trans us
        rw [forced (lockedTrap L) h hx hy xy hz xz zy.symm (out i m) e.symm (out u us) zu via,
          Equiv.swap_apply_left]
        exact nt.1
      rw [forced (lockedTrap L) h hx hj xj hy xy jy (out i m) e.symm mv yv (reverse m mv),
        Equiv.swap_apply_of_ne_of_ne diff (Ne.symm nt.1)]
      exact fun a => jy ((rainbow L hx h).2.1 (mem_filter.mpr ⟨hj,xj⟩)
        (mem_filter.mpr ⟨hy,xy⟩) a.symm)
    have eq := force (change h S _ safe)
    have zs : z ∉ S := fun m => (out z m).2.2 xz
    simp only [ite_eq_left vs,ite_eq_right zs,force h,Equiv.swap_apply_left,nt.2] at eq
  · have a := slide L h hx hy xy
    let f := Function.update c x (c y)
    have safe : ∀ i ∈ S, i ∈ H → i ≠ y → ∀ j ∉ S, j ∈ H → j ≠ y →
        G.Adj i j → Equiv.swap (f v) (f x) (f i) ≠ f j := by
      intro i m _ _ j n hj nj e
      exact (other ⟨j,hj,nj,edge i m j n hj e,i,m,e.symm⟩).elim
    have b := change a S _ safe
    have xs : x ∉ S := fun m => (out x m).2.1 rfl
    apply mv.2.1
    apply (rainbow L hy b).2.1 (mem_filter.mpr ⟨mv.1,yv⟩) (mem_filter.mpr ⟨hx,xy.symm⟩)
    simp only [ite_eq_left vs,ite_eq_right xs,f,Equiv.swap_apply_left]

omit L in
theorem clique_of_sealed {Live : V → (V → Fin k) → Prop} (T : Trap G H Live)
    (hx : x ∈ H) (h : Live x c)
    (shut : ∀ {y v}, y ∈ H → G.Adj x y → v ∈ outside G H x → G.Adj y v → False) :
    G.IsNClique (k+1) (insert x (N G H x)) := by
  let D := insert x (N G H x)
  have size : D.card = k+1 := by
    rw [show D = insert x (N G H x) from rfl,card_insert_of_notMem,
        (T.full hx h).1]
    simp [N]
  have eq (a) (m : a ∈ D) : insert a (N G H a) = D := by
    rcases mem_insert.mp m with rfl|n
    · rfl
    obtain ⟨ma,xa⟩ := mem_filter.mp n
    apply eq_of_subset_of_card_le
    · apply insert_subset (mem_insert_of_mem n)
      intro b nb
      obtain ⟨mb,ab⟩ := mem_filter.mp nb
      by_cases bx : b = x
      · exact mem_insert.mpr (.inl bx)
      refine mem_insert_of_mem (mem_filter.mpr ⟨mb,?_⟩)
      by_contra bad
      exact shut ma xa ⟨mb,bx,bad⟩ ab
    rw [size,card_insert_of_notMem (by simp [N]),(T.full ma (T.move h hx ma xa)).1]
  refine ⟨?_,size⟩
  intro a ha b hb ne
  have mb : b ∈ D := hb
  rw [← eq a ha] at mb
  exact (mem_filter.mp ((mem_insert.mp mb).resolve_left ne.symm)).2

/-- A single stuck blank certifies a complete component around itself. -/
theorem complete (three : 3 ≤ k) (hx : x ∈ H) (h : Hole G H x c) :
    G.IsNClique (k+1) (insert x (N G H x)) :=
  clique_of_sealed (lockedTrap L) hx h (fun a b => sealed L three h hx a b)

omit L [DecidableEq V] in
/-- Brooks' bound at every degree at least three. -/
theorem brooks [Fintype V] (three : 3 ≤ k)
    (bound : ∀ x, G.degree x ≤ k) (free : G.CliqueFree (k+1)) : G.Colorable k := by
  classical
  let F := univ.powerset.filter (fun S : Finset V => ¬ ∃ c : V → Fin k, Proper G S c)
  by_cases ne : F.Nonempty
  · obtain ⟨S,m,small⟩ := exists_min_image F card ne
    have bad := (mem_filter.mp m).2
    have lock : Locked G S k := by
      refine ⟨bad,fun x _ => le_trans (card_le_card ?_) ((G.card_neighborFinset_eq_degree x).le.trans (bound x))⟩
      exact fun v mv => (G.mem_neighborFinset x v).mpr (mem_filter.mp mv).2
    have pos : S.Nonempty := by
      by_contra n
      apply bad
      exact ⟨fun _ => ⟨0,by omega⟩,fun a ma => (n ⟨a,ma⟩).elim⟩
    obtain ⟨x,hx⟩ := pos
    have ex : ∃ c : V → Fin k, Proper G (S.erase x) c := by
      by_contra n
      exact (small _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),n⟩)).not_gt
        (card_lt_card (erase_ssubset hx))
    obtain ⟨c,hc⟩ := ex
    exact (free _ (complete lock three hx (c := c)
      (fun a ma na b mb nb => hc a (mem_erase.mpr ⟨na,ma⟩) b (mem_erase.mpr ⟨nb,mb⟩)))).elim
  have ex : ∃ c : V → Fin k, Proper G univ c := by
    by_contra n
    exact ne ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n⟩⟩
  obtain ⟨c,hc⟩ := ex
  exact ⟨Coloring.mk c (fun {a b} => hc a (mem_univ _) b (mem_univ _))⟩

#print axioms forced
#print axioms sealed
#print axioms complete
#print axioms brooks
end Blank
