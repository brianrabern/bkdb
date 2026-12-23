import Six.Promotions

/-! # Counting distinct promotions and their paths -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R : Finset V}

/-- The number of ordered pairs of adjacent highs. -/
def links (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :=
  ∑ x ∈ highs G J, degIn G (highs G J) x

def live (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :=
  (highs G J).filter fun x => 0 < degIn G (highs G J) x

omit [DecidableEq V] [Fintype V] in
theorem live_sum (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) :
    ∑ x ∈ live G J, degIn G (highs G J) x = links G J :=
  sum_subset (filter_subset _ _) fun _ hi n => Nat.eq_zero_of_not_pos
    (fun p => n (mem_filter.mpr ⟨hi,p⟩))

/-- Paths of the highs and the destination path for each promoted vertex. -/
structure Ledger (G : SimpleGraph V) [DecidableRel G.Adj] (J R : Finset V) where
  d : ∀ v, G.degree v ≤ 6
  free : G.CliqueFree 3
  best : Best G J R
  path : V → Finset V
  act : ∀ x ∈ highs G J, Active G J R x (path x)
  M : Finset V
  src : V → V
  pos : V → V
  dst : V → Finset V
  book : ∀ t ∈ M, Promotion G J R (src t) (path (src t)) (pos t) t (dst t)
  active : ∀ t ∈ M, src t ∈ live G J
  size : 4 * links G J ≤ M.card

theorem ledger [Nonempty V] (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3) (b : Best G J R) :
    Nonempty (Ledger G J R) := by
  classical
  choose! path act using (show ∀ x ∈ highs G J, ∃ T, Active G J R x T from
    fun _ m => activity d free b.1 (mem_highs.mp m))
  let pool := fun x => (path x).biUnion (fresh G J x)
  let M := (live G J).biUnion pool
  have record : ∀ x ∈ highs G J, ∀ p ∈ path x, ∀ t ∈ fresh G J x p,
      ∃ D, Promotion G J R x (path x) p t D := by
    intro x hx p hp t i
    obtain ⟨D,r⟩ := activity d free ((act x hx).step hp).opt (mem_highs.mp (mem_anchors.mp i).1)
    exact ⟨D,act x hx,hp,i,r⟩
  have ticket : ∀ x ∈ highs G J, ∀ t ∈ pool x,
      ∃ p D, Promotion G J R x (path x) p t D := by
    intro x hx t ht
    obtain ⟨p,hp,i⟩ := mem_biUnion.mp ht
    exact ⟨p,record x hx p hp t i⟩
  have all : ∀ t ∈ M, ∃ x p D, x ∈ live G J ∧ Promotion G J R x (path x) p t D := by
    intro t ht
    obtain ⟨x,hx,i⟩ := mem_biUnion.mp ht
    obtain ⟨p,D,z⟩ := ticket x (mem_filter.mp hx).1 t i
    exact ⟨x,p,D,hx,z⟩
  choose! src pos dst book using all
  refine ⟨⟨d,free,b,path,act,M,src,pos,dst,fun _ i => (book _ i).2,fun _ i => (book _ i).1,?_⟩⟩
  have dis : Set.PairwiseDisjoint (↑(live G J) : Set V) pool := by
    intro x hx y hy n
    refine disjoint_left.mpr fun t i j => ?_
    obtain ⟨_,_,u⟩ := ticket x (mem_filter.mp hx).1 t i
    obtain ⟨_,_,v⟩ := ticket y (mem_filter.mp hy).1 t j
    exact n (u.unique d free v).1
  unfold M
  rw [card_biUnion dis,← live_sum,mul_sum]
  refine sum_le_sum fun x hi => ?_
  have hx := (mem_filter.mp hi).1
  have dj : Set.PairwiseDisjoint (↑(path x) : Set V) (fresh G J x) := by
    intro p hp q hq n
    refine disjoint_left.mpr fun t i j => ?_
    obtain ⟨_,u⟩ := record _ hx _ hp _ i
    obtain ⟨_,v⟩ := record _ hx _ hq _ j
    exact n (u.unique d free v).2.1
  unfold pool
  rw [card_biUnion dj]
  refine le_trans (Nat.mul_le_mul_right _ (act x hx).large) ?_
  simpa using (sum_le_sum (s := path x) fun p hp => many d free b (act x hx) hp)

omit [Fintype V] [DecidableEq V] in
theorem incidence (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ i ∈ A, degIn G B i = ∑ j ∈ B, degIn G A j := by
  simp only [degIn,anchors,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [G.adj_comm]

namespace Ledger
variable (w : Ledger G J R)

def destinations := w.M.image w.dst

theorem srcHigh {t : V} (i : t ∈ w.M) : w.src t ∈ highs G J :=
  mem_highs.mpr (w.book t i).src.high

theorem split : Disjoint (highs G J) w.M := by
  intro A h k i hi
  have l := (mem_highs.mp (h hi)).2
  have m := ((w.book i (k hi)).profile w.d w.free).2.2.2
  omega

theorem budget :
    ∑ t ∈ w.M, degIn G (live G J) t + links G J ≤ 4 * (live G J).card := by
  rw [incidence,← live_sum,← sum_add_distrib,mul_comm]
  have sub : w.M ∪ highs G J ⊆ J := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ((w.book i h).profile w.d w.free).1
    exact (mem_highs.mp h).1
  calc
    _ ≤ ∑ _x ∈ live G J, 4 := by
      refine sum_le_sum fun x hx => ?_
      rw [← degIn_union w.split.symm]
      exact (degIn_mono sub x).trans (mem_highs.mp (mem_filter.mp hx).1).2.le
    _ = _ := by simp

theorem cross {t u : V} (i : t ∈ w.M) (j : u ∈ w.M)
    (e : w.dst t = w.dst u) (n : t ≠ u) : G.Adj t (w.src u) := by
  have a := w.book t i
  rw [e] at a
  exact (w.book u j).shared w.d w.free a n.symm

theorem charge (D : Finset V) :
    let F := w.M.filter fun t => w.dst t = D
    2 * F.card ≤ 2 + ∑ t ∈ F, degIn G (live G J) t := by
  let F := w.M.filter fun t => w.dst t = D
  have inj : Set.InjOn w.src (F : Set V) := by
    intro t ht u hu e
    obtain ⟨i,r⟩ := mem_filter.mp ht
    obtain ⟨j,s⟩ := mem_filter.mp hu
    by_contra n
    have a := w.cross i j (r.trans s.symm) n
    rw [← e] at a
    exact ((w.book t i).profile w.d w.free).2.2.1 a
  have low : ∀ t ∈ F, F.card - 1 ≤ degIn G (live G J) t := by
    intro t ht
    have sub : (F.erase t).image w.src ⊆ anchors G (live G J) t := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨n,j⟩ := mem_erase.mp hu
      obtain ⟨i,r⟩ := mem_filter.mp ht
      obtain ⟨k,s⟩ := mem_filter.mp j
      exact mem_anchors.mpr ⟨w.active _ k,w.cross i k (r.trans s.symm) n.symm⟩
    have l := card_le_card sub
    rw [card_image_of_injOn (inj.mono (show (↑(F.erase t) : Set V) ⊆ ↑F from
      fun _ z => (mem_erase.mp z).2)),card_erase_of_mem ht] at l
    exact l
  have k := sum_le_sum low
  rw [sum_const,smul_eq_mul] at k
  change 2 * F.card ≤ 2 + ∑ t ∈ F, degIn G (live G J) t
  by_cases h : F.card ≤ 2
  · interval_cases m : F.card <;> simp at k ⊢
    omega
  have := Nat.mul_le_mul_left F.card (show 2 ≤ F.card - 1 by omega)
  omega

theorem shared_bound :
    2 * w.M.card + links G J ≤ 2 * w.destinations.card + 4 * (live G J).card := by
  have m : ∀ i ∈ w.M, w.dst i ∈ w.destinations := fun _ h => mem_image_of_mem _ h
  have k := sum_le_sum (s := w.destinations) (fun D _ => w.charge D)
  rw [← mul_sum,sum_card_fiberwise_eq_card_filter,filter_true_of_mem m,sum_add_distrib,
    sum_const,smul_eq_mul,sum_fiberwise_of_maps_to m] at k
  have := w.budget
  omega

theorem paths : 5 * links G J ≤ 2 * w.destinations.card := by
  have l : (live G J).card ≤ links G J := by
    rw [← live_sum]
    simpa using (sum_le_sum (s := live G J) (fun i hi =>
      (show 1 ≤ degIn G (highs G J) i from (mem_filter.mp hi).2)))
  have := w.size
  have := w.shared_bound
  omega

end Ledger
end BK9.Six
