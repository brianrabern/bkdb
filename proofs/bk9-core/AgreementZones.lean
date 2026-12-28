import AgreementTerritory

/-! Put each of two prescribed high terminals in its own high clique.
The third terminal can even be low. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T D U : Finset V} {x y z u v : V} {c : V → ℕ} {b : ℕ}

def Near (G : SimpleGraph V) (x u : V) := x = u ∨ G.Adj x u

open scoped Classical in
noncomputable def zone (G : SimpleGraph V) (x y u : V) : Fin 3 :=
  if Near G x u then 0 else if Near G y u then 1 else 2

def Clear (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x z : V)
    (c : V → ℕ) (b : ℕ) :=
  ∀ u, HighAt G S u → G.Adj x u → G.Adj z u → c u ≠ b

omit [Fintype V] [DecidableEq V] in
theorem across (f : Frame G S) (hx : HighAt G S x) (hu : HighAt G S u)
    (hv : HighAt G S v) (e : G.Adj u v) : Near G x u → Near G x v := by
  rintro (rfl|l)
  · exact .inr e
  exact or_iff_not_imp_left.mpr fun d => f.cluster hx hv hu d l e.symm

theorem Least.screen (h : Least G S) (sub : R ⊂ S) (hx : HighAt G S x)
    (az : ForcedPair G R x z) (dx : degIn G R x ≤ 4)
    (dz : degIn G R z < degIn G S z) (hc : FourOn G R c) :
    ∃ w, ∀ b, b ≠ c w → Clear G S x z c b := by
  have zs := sub.1 az.2.1
  by_cases hz : HighAt G S z
  · exact ⟨x,fun _ _ u hu e g =>
      (hc.valid x az.1 z az.2.1 (h.frame.cluster hx hz hu az.2.2.1 e g) (az.2.2.2 _ hc)).elim⟩
  have lo : z ∈ lowPart G 4 S := by
    have := h.crit.min_degree zs
    have := h.frame.cap z zs
    have : degIn G S z ≠ 5 := fun d => hz ⟨zs,d⟩
    exact mem_filter.mpr ⟨zs,by omega⟩
  have small : degIn G R z ≤ 3 := by have := (mem_filter.mp lo).2; omega
  obtain ⟨Q,hi,sz,cl,xm,w,wm,zw⟩ := h.mixed sub lo hx small dx
    ⟨az.2.1,az.1,az.2.2.1.symm,fun d g => (az.2.2.2 d g).symm⟩
  refine ⟨w,fun b d u hu e g eq => ?_⟩
  have um : u ∈ Q := by
    by_contra no
    obtain ⟨i,m,a⟩ := exists_mem_ne (show 1 < Q.card by omega) x
    have ui := h.frame.cluster hu (hi i m) hx (fun r => no (r.symm ▸ m)) e.symm (cl _ m _ xm a)
    exact a (h.frame.single hi sz cl u hu.1 no i m x xm ui e.symm)
  exact d (eq.symm.trans (congrArg c (h.frame.single hi sz cl z zs (fun m => hz (hi z m))
    u um w wm g zw)))

omit [Fintype V] in
theorem zoneSafe (f : Frame G S) (hx : HighAt G S x) (hy : HighAt G S y)
    (outside : ∀ i ∈ R \ T, HighAt G S i ∨ i = z)
    (az : ForcedPair G R x z) (ay : ForcedPair G R x y) (diff : y ≠ z)
    (hc : FourOn G R c) (l : Clear G S x z c b) (r : Clear G S y z c b) :
    ∀ u ∈ R \ T, ∀ v ∈ R \ T, G.Adj u v → Equiv.swap (c x) b (c u) = c v →
      zone G x y u = zone G x y v := by
  have xz := az.2.2.2 _ hc
  have yz := (ay.2.2.2 _ hc).symm.trans xz
  have one {i j} (m : i ∈ R)
      (eq : c i = c z) (a : Clear G S i z c b) (hj : HighAt G S j ∨ j = z)
      (e : G.Adj z j) (k : c j = b) : ¬Near G i j := by
    have jh := hj.resolve_right e.ne.symm
    rintro (rfl|g)
    · exact hc.valid _ m _ az.2.1 e.symm eq
    exact a j jh g e k
  intro u m v n e eq
  have side {i} (a : i ∈ R \ T) (g : G.Adj z i) (k : c i = b) :
      zone G x y z = zone G x y i := by
    have qx : ¬Near G x z := fun o => o.elim az.2.2.1
      (fun p => hc.valid _ az.1 _ az.2.1 p xz)
    have qy : ¬ Near G y z := by
      rintro (t|p)
      · exact diff t
      exact hc.valid _ ay.2.1 _ az.2.1 p yz
    have ix := one az.1 xz l (outside i a) g k
    have iy := one ay.2.1 yz r (outside i a) g k
    simp [zone,qx,qy,ix,iy]
  rcases outside u m with hu|rfl
  · rcases outside v n with hv|rfl
    · have near {w} (hw : HighAt G S w) : Near G w u ↔ Near G w v :=
        ⟨across f hw hu hv e,across f hw hv hu e.symm⟩
      unfold zone
      split_ifs <;> (have a := near hx; have b := near hy; first | rfl | tauto)
    apply (side m e.symm _).symm
    rw [← xz] at eq
    exact (Equiv.swap (c x) b).injective (eq.trans (Equiv.swap_apply_right ..).symm)
  exact side n e (by rw [← eq,← xz,Equiv.swap_apply_left])

/-- Measure degrees at any intermediate stage between S and R. -/
def interior (G : SimpleGraph V) [DecidableRel G.Adj] (R W : Finset V) (x y z : V) :=
  (R.filter fun i => degIn G W i ≤ 4) \ {x,y,z}

theorem Least.span (h : Least G S) {W : Finset V} (incl : R ⊆ W) (ws : W ⊆ S)
    (sub : R ⊂ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (ay : ForcedPair G R x y) (az : ForcedPair G R x z) (diff : y ≠ z)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (dz : degIn G R z < degIn G S z) (hc : FourOn G R c) :
    let T := interior G R W x y z
    ∃ b < 4, b ≠ c x ∧ ∃ D U, District G R T D ∧ District G R T U ∧ Apart G R D U ∧
      (∀ i ∈ D, degIn G R i = 4) ∧ (∀ i ∈ U, degIn G R i = 4) ∧
      Spans G R T D U c (Equiv.swap (c x) b) (zone G x y) := by
  let T := interior G R W x y z
  have tr : T ⊆ R := sdiff_subset.trans (filter_subset ..)
  have lo : ∀ i ∈ T, degIn G R i ≤ 4 := fun i m =>
    (degIn_mono incl i).trans (mem_filter.mp (mem_sdiff.mp m).1).2
  have out {i} (m : i ∈ R) (k : i ∈ ({x,y,z} : Finset V)) : i ∈ R \ T :=
    mem_sdiff.mpr ⟨m,fun n => (mem_sdiff.mp n).2 k⟩
  have mx := out ay.1 (by simp)
  have my := out ay.2.1 (by simp)
  have mz := out az.2.1 (by simp)
  have yz : ForcedPair G R y z :=
    ⟨ay.2.1,az.2.1,diff,fun d k => (ay.2.2.2 d k).symm.trans (az.2.2.2 d k)⟩
  obtain ⟨v,l⟩ := h.screen sub hx az dx dz hc
  obtain ⟨w,r⟩ := h.screen sub hy yz dy dz hc
  obtain ⟨b,m,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #({c x,c v,c w} : Finset ℕ) < #(range 4) by
      rw [card_range]
      have := card_insert_le (c x) ({c v,c w} : Finset ℕ)
      have := card_insert_le (c v) ({c w} : Finset ℕ)
      simp only [card_singleton] at *
      omega)
  simp only [mem_insert,mem_singleton,not_or] at n
  have inv : Involutive (Equiv.swap (c x) b) := by intro i; simp
  have cl : ∀ i ∈ range 4, Equiv.swap (c x) b i ∈ range 4 := by
    intro i k
    by_cases a : i = c x
    · rw [a,Equiv.swap_apply_left]; exact m
    by_cases d : i = b
    · rw [d,Equiv.swap_apply_right]; exact mem_range.mpr (hc.bound _ ay.1)
    rwa [Equiv.swap_apply_of_ne_of_ne a d]
  have outside : ∀ i ∈ R \ T, HighAt G S i ∨ i = z := by
    intro i k
    obtain ⟨a,g⟩ := mem_sdiff.mp k
    by_cases thin : degIn G W i ≤ 4
    · have mm : i ∈ ({x,y,z} : Finset V) :=
        Classical.byContradiction fun d => g (mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,thin⟩,d⟩)
      simp only [mem_insert,mem_singleton] at mm
      rcases mm with rfl|rfl|rfl
      · exact .inl hx
      · exact .inl hy
      exact .inr rfl
    have := h.frame.cap _ (sub.1 a)
    have := degIn_mono (G := G) ws i
    exact .inl ⟨sub.1 a,by omega⟩
  have far {i j} (a : ForcedPair G R i j) : ¬ Near G i j := fun o => o.elim a.2.2.1
    (fun e => hc.valid _ a.1 _ a.2.1 e (a.2.2.2 _ hc))
  exact ⟨b,mem_range.mp m,n.1,territories tr lo mx my mz ay az hc inv cl
    (by rw [Equiv.swap_apply_left]; exact n.1) (by simp [zone,Near])
    (by simp [zone,far ay,show Near G y y from .inl rfl])
    (by simp [zone,far az,far yz])
    (zoneSafe h.frame hx hy outside az ay diff hc (l _ n.2.1) (r _ n.2.2))⟩

end BK9.V3.Agreement
