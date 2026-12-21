import DisjointSix.Motion

/-! ## MoonInner.Triangles -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

theorem four_seen {a b c d : V} (hl : Low4 E Q N x)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ea : OAdj E x a) (eb : OAdj E x b) (ec : OAdj E x c) (ed : OAdj E x d) :
    x ∉ Q.biUnion N ∧ ∀ u, OAdj E x u → u = a ∨ u = b ∨ u = c ∨ u = d := by
  let S : Finset V := {a,b,c,d}
  have hS : S.card = 4 := by
    unfold S
    simp [ab,ac,ad,bc,bd,cd]
  have hx : x ∉ S := by simp [S,ea.1,eb.1,ec.1,ed.1]
  have he : ∀ u ∈ S, ({x,u} : Finset V) ∈ E := by
    intro u hu
    simp only [S,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    exacts [ea.2,eb.2,ec.2,ed.2]
  have hd := hl.2
  have := b2_star_le hx he
  have hle := base_le x E Q N
  refine ⟨fun hm => ?_,?_⟩
  · rw [deg,ite_eq_left hm] at hd
    omega
  intro u hu
  obtain ⟨v,hv,eq⟩ := b2_star_eq hx he (by omega) hu.2 (mem_insert_self _ _)
  rw [pair_right_eq eq hu.1.symm]
  simpa [S] using hv

theorem two_tips {p q : V} (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (pq : p ≠ q) (lx : Low4 E Q N x) (ly : Low4 E Q N y) (lz : Low4 E Q N z)
    (xy : OAdj E x y) (xz : OAdj E x z) (yz : OAdj E y z)
    (xp : OAdj E x p) (yp : OAdj E y p) (zp : OAdj E z p)
    (xq : OAdj E x q) (yq : OAdj E y q) (zq : OAdj E z q) : False := by
  by_cases h : OAdj E p q
  · exact mn.2.1 (Or.inl ⟨{x,y,z,p,q},
      card_five xy.1 xz.1 xp.1 xq.1 yz.1 yp.1 yq.1 zp.1 zq.1 pq,
      oclique_five xy.2 xz.2 xp.2 xq.2 yz.2 yp.2 yq.2 zp.2 zq.2 h.2⟩)
  refine tri x y z p q xy.1 xz.1 yz.1 pq h ?_
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact ⟨lx,(four_seen lx yz.1 yp.1 yq.1 zp.1 zq.1 pq xy xz xp xq).1,xp.symm,xq.symm⟩
  · exact ⟨ly,(four_seen ly xz.1 xp.1 xq.1 zp.1 zq.1 pq xy.symm yz yp yq).1,yp.symm,yq.symm⟩
  exact ⟨lz,(four_seen lz xy.1 xp.1 xq.1 yp.1 yq.1 pq xz.symm yz.symm zp zq).1,zp.symm,zq.symm⟩

variable [Fintype V]

/-- The alternate move through z puts y next to x, and forces the old cycle to be a triangle. -/
theorem Pos.triangle {p : V} (s : Pos E Q N P T x A B)
    (rx : Ring E Q N P (insert x A)) (hz : Near E N P (insert x A) z)
    (hp : Near E N P (insert x A) p) (zp : z ≠ p) (lz : Low4 E Q N z)
    (hy : y ∈ B) (ly : Low4 E Q N y) (xz : OAdj E x z) (xp : OAdj E x p)
    (yz : OAdj E y z) (yp : OAdj E y p) : OAdj E x y ∧ OAdj E z p := by
  have s1 := s.send hz lz
  have hy' := hit_pair s1.tight s1.best.first (mem_insert_of_mem hy) yz.symm
  have s2 := s1.send hy' ly
  have pA := mem_erase.mpr ⟨zp.symm,hp.1⟩
  have p' := hit_pair s2.tight s2.best.first (mem_insert_of_mem pA) yp
  obtain ⟨ry,link⟩ := rx.reclose hz s2.tight (s.dis hy) s2.best.first hp zp.symm p'
  have xy := (link x s.best.first xz.symm).symm
  have exz := mem_inside.mpr ⟨xz.symm.2,pair_subset_of_mem hz.1 s.best.first.1⟩
  obtain ⟨b,bx,bz,hb,ezb⟩ := rx.other hz exz xz.1
  have zb : OAdj E z b := ⟨bz.symm,(mem_inside.mp ezb).1⟩
  have yb := link _ hb zb
  have eq := ry.two s2.best.first (mem_insert_of_mem (mem_erase.mpr ⟨xz.1,s.best.first.1⟩))
    (mem_insert_of_mem pA) (mem_insert_of_mem (mem_erase.mpr ⟨bz,hb.1⟩)) xy.symm yp yb xp.1 bx.symm
  exact ⟨xy,eq.symm ▸ zb⟩

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Return -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

theorem Tight.pin_pair (t : Tight E Q N P A) (hx : Near E N P A x)
    (hy : Near E N P A y) (xy : OAdj E x y) {i j : Fin 2}
    (hxi : x ∈ N (P i)) (hyj : y ∈ N (P j)) : i = j := by
  by_contra ne
  obtain ⟨c,hc,he,hp⟩ := hx.2
  have xp := onPins_iff.mpr ⟨i,hxi⟩
  obtain ⟨e,he',_,uniq⟩ := t.one_pin_edge hx xp
  have eq := uniq _ (mem_inside.mpr ⟨xy.2,pair_subset_of_mem hx.1 hy.1⟩) (mem_insert_self _ _)
  refine t.fail ⟨Function.update c x j.val,fun v => ?_,fun g hg => ?_,fun a v hv ha => ?_⟩
  · by_cases h : v = x
    · simpa [h] using j.isLt
    rw [Function.update_of_ne h]
    exact hc _
  · by_cases h : x ∈ g
    · rw [(uniq g hg h).trans eq.symm]
      refine ⟨y,by simp,x,by simp,?_⟩
      rw [Function.update_of_ne xy.1.symm, Function.update_self]
      exact hp j y (mem_erase.mpr ⟨xy.1.symm,hy.1⟩) hyj
    rw [← del_inside] at he
    obtain ⟨u,hu,v,hv,huv⟩ := he _ (mem_del.mpr ⟨hg,h⟩)
    refine ⟨u,hu,v,hv,?_⟩
    rw [Function.update_of_ne (fun e : u = x => h (e ▸ hu)),
      Function.update_of_ne (fun e : v = x => h (e ▸ hv))]
    exact huv
  · by_cases h : v = x
    · subst v
      have e := P.injective (t.rows.sep _ (t.valid a) _ (t.valid i) x ha hxi)
      rw [Function.update_self,e]
      exact fun heq => ne (Fin.ext heq.symm)
    rw [Function.update_of_ne h]
    exact hp _ _ (mem_erase.mpr ⟨h,hv⟩) ha

variable [Fintype V]

theorem Pos.standard {p : V} (s : Pos E Q N P T x A B)
    (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (rx : Ring E Q N T (insert x B))
    (hz : Near E N P (insert x A) z) (hp : Near E N P (insert x A) p)
    (lz : Low4 E Q N z) (hy : y ∈ B) (ly : Low4 E Q N y)
    (xy : OAdj E x y) (xz : OAdj E x z) (yz : OAdj E y z)
    (xp : OAdj E x p) (yp : OAdj E y p) (zp : OAdj E z p) : False := by
  have zA := (mem_insert.mp hz.1).resolve_left xz.1.symm
  have pA := (mem_insert.mp hp.1).resolve_left xp.1.symm
  have y0 := hit_pair s.swap.tight s.swap.best.first (mem_insert_of_mem hy) xy
  have exy := mem_inside.mpr ⟨xy.2,pair_subset_of_mem s.swap.best.first.1 y0.1⟩
  obtain ⟨q,qy,qx,hq,exq⟩ := rx.other s.swap.best.first exy xy.1.symm
  have xq : OAdj E x q := ⟨qx.symm,(mem_inside.mp exq).1⟩
  have qB := (mem_insert.mp hq.1).resolve_left qx
  have pq : p ≠ q := fun e => s.dis qB (e ▸ hp.1)
  have zq := (s.swap.alt rx y0 xy.1.symm zA hz lz yz.symm).2 q hq xq
  have s' := s.swap.send y0 ly
  have s'' := s'.sendVia zA yz lz
  have zx := hit_pair s''.tight s''.best.first
    (mem_insert_of_mem (mem_erase.mpr ⟨xy.1,s.swap.best.first.1⟩)) xz.symm
  have ⟨_,link⟩ := rx.reclose y0 s''.tight (s.swap.dis zA) s''.best.first
    s.swap.best.first xy.1 zx
  obtain ⟨b,bx,by',hb,eyb⟩ := rx.other y0
    (mem_inside.mpr ⟨xy.symm.2,pair_subset_of_mem y0.1 s.swap.best.first.1⟩) xy.1
  have yb : OAdj E y b := ⟨by'.symm,(mem_inside.mp eyb).1⟩
  have zb := link _ hb yb
  have hbB := (mem_insert.mp hb.1).resolve_left bx
  have opts := (four_seen lz xy.1 xp.1 xq.1 yp.1 qy.symm pq xz.symm yz.symm zp zq).2 b zb
  have hbp : b ≠ p := fun e => s.dis hbB (e.symm ▸ hp.1)
  have bq := ((opts.resolve_left bx).resolve_left by').resolve_left hbp
  exact two_tips mn tri pq s.low ly lz xy xz yz xp yp zp xq (bq ▸ yb) zq

theorem Pos.again {p : V} (s : Pos E Q N P T x A B) (sf : Fine E Q N P T x A B)
    (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (rx : Ring E Q N P (insert x A)) (hz : Near E N P (insert x A) z)
    (hp : Near E N P (insert x A) p) (ne : z ≠ p) (lz : Low4 E Q N z)
    (hy : y ∈ B) (ly : Low4 E Q N y) (xz : OAdj E x z) (xp : OAdj E x p)
    (yz : OAdj E y z) (yp : OAdj E y p)
    (lock : y ∉ onPins N T → ¬ Locked E N T B y) : False := by
  obtain ⟨xy,zp⟩ := s.triangle rx hz hp ne lz hy ly xz xp yz yp
  by_cases xn : x ∈ onPins N T
  · have yn := hit_pair s.swap.tight s.swap.best.first (mem_insert_of_mem hy) xy
    have ypin : y ∈ onPins N T := by
      by_contra hn
      have ly' := s.swap.tight.lock s.swap.best.first xn yn xy.1.symm
      rw [erase_insert s.swap.best.miss] at ly'
      exact lock hn ly'
    have sz := s.send hz lz
    have eq := (s.tight.eq _ hz).trans (s.tight.eq _ s.best.first).symm
    have dd := disjoint_left.mp rx.empty
    have fs := (sf.shift hz eq (by
      rw [pin,pin,ite_eq_right (dd (mem_mark.mpr hz)),ite_eq_right (dd (mem_mark.mpr s.best.first))])).swap
    have yn' := hit_pair sz.tight sz.best.first (mem_insert_of_mem hy) yz.symm
    have zpin : z ∈ onPins N T := by
      by_contra hn
      exact disjoint_left.mp (fs.ring sz.tight hn).empty (mem_mark.mpr yn') ypin
    obtain ⟨i,hi⟩ := onPins_iff.mp xn
    obtain ⟨j,hj⟩ := onPins_iff.mp ypin
    obtain ⟨k,hk⟩ := onPins_iff.mp zpin
    have ij := s.swap.tight.pin_pair s.swap.best.first yn xy hi hj
    have kj := sz.tight.pin_pair sz.best.first yn' yz.symm hk hj
    have h3 : 2 < (N (T j)).card := two_lt_card_iff.mpr ⟨x,y,z,ij ▸ hi,hj,kj ▸ hk,xy.1,xz.1,yz.1⟩
    exact h3.not_ge (s.b.rows.size _ (s.best.pair.snd _))
  exact s.standard mn tri (sf.swap.ring s.swap.tight xn) hz hp lz hy ly xy xz yz xp yp zp

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Target -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

def ends (P : Fin 2 ↪ V) : Finset V := {P 0,P 1}

def Tall (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (v : V) :=
  Can E Q N 4 v ∧ deg E Q N v = 5

/-- Two contacts with two common neighbours. -/
structure Twins (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (i y b : V) : Prop where
  row : i ∈ Q
  diff : y ≠ b
  slots : ∃ u v, u ≠ v ∧ N i = {u,v} ∧ OAdj E u v
  see : ∀ v ∈ N i, Can E Q N 4 v ∧ OAdj E v y ∧ OAdj E v b

/-- The low case in §7, including its fourth neighbour. -/
structure Wing (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (i y b g : V)  : Prop extends Twins E Q N i y b where
  low : Low4 E Q N y
  high : Tall E Q N b
  fourth : Tall E Q N g
  distinct : b ≠ g
  yb : OAdj E y b
  yg : OAdj E y g

/-- The last local configuration of §6. -/
def Peak (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (P : Fin 2 ↪ V) : Prop :=
  ∃ H u v, Tall E Q N H ∧ Tall E Q N u ∧ Tall E Q N v ∧
    Twins E Q N (P 0) H u ∧ Twins E Q N (P 1) H v ∧ u ≠ v ∧ ({H,u,v} : Finset V) ∈ E

def Situated (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (U B : Finset V) : Prop :=
  ∃ g₀ g₁, (∃ y b, Wing E Q N (P 0) y b g₀) ∧ (∃ y b, Wing E Q N (P 1) y b g₁) ∧
    ∀ i ∈ Q, i ∉ ends P → ∀ y b g, Wing E Q N i y b g → y ∈ B → b ∈ B →
      g ∈ mark E N P U → g = g₀ ∨ g = g₁

structure Opening [Fintype V] (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (U B : Finset V) : Prop where
  pair : Compatible Q P T
  cover : U ∪ B = univ
  dis : Disjoint U B
  side : Side E N T B
  tight : Tight E Q N P U
  pins : ∀ i, ∃ w ∈ mark E N P U, ∃ r ∈ B, N (P i) = {w,r}
  regular : ∀ i ∈ Q, i ∉ ends P → N i ⊆ U \ mark E N P U ∧
    ∀ c : V → ℕ, (∀ x, c x < 2) →
      (∀ e ∈ inside E (U \ mark E N P U), ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y) →
      (N i).image c = range 2

def FinishAt [Fintype V] (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) : Prop :=
  ∃ U B, Opening E Q N P T U B ∧ (Peak E Q N P ∨ Situated E Q N P U B)

def LastStep [Fintype V] (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) : Prop :=
  ∀ {P T h A B}, State E Q N P T h A B → FinishAt E Q N P T ∨ FinishAt E Q N T P
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Seed -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

def pairOf (a b : V) (n : a ≠ b) : Fin 2 ↪ V where
  toFun i := if i = 0 then a else b
  inj' := by intro i j; fin_cases i <;> fin_cases j <;> simp [n,Ne.symm n]

omit [DecidableEq V] in
@[simp] theorem pairOf_apply (n : a ≠ b) (i : Fin 2) :
    pairOf a b n i = if i = 0 then a else b := rfl

@[simp] theorem ends_pairOf (n : a ≠ b) : ends (pairOf a b n) = {a,b} := by
  rfl

theorem end_mem (P : Fin 2 ↪ V) (u : Fin 2) : P u ∈ ends P := by
  fin_cases u <;> simp [ends]

theorem end_size (P : Fin 2 ↪ V) : (ends P).card = 2 := card_pair (P.injective.ne (by decide))
theorem Compatible.sub (r : Compatible Q P T) : ends P ⊆ Q :=
  insert_subset (r.fst _) (singleton_subset_iff.mpr (r.fst _))
theorem Compatible.dis (r : Compatible Q P T) : Disjoint (ends P) (ends T) := by
  simp [ends,r.swap.diff]

variable [Fintype V]
def slot (h : V) (g : V → V) (P : Fin 2 ↪ V) :=
  (univ.erase h).filter fun x => g x ∈ ends P

theorem assign {c : V → ℕ} {f : Fin 4 ↪ V}
    (bd : ∀ x, c x < 4) (col : ∀ e ∈ del E h, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y)
    (fit : ∀ a, ∀ x ∈ Drop N h (f a), c x ≠ a.val) (P : Fin 2 ↪ V) :
    Side E N P (slot h (fun v => f ⟨c v,bd v⟩) P) := by
  let g := fun v => f ⟨c v,bd v⟩
  let a := fun x => if g x = P 0 then 0 else 1
  have rep (x) (m : x ∈ slot h g P) (i : Fin 2) : a x = i.val ↔ g x = P i := by
    have u : g x = P 0 ∨ g x = P 1 := by simpa [ends] using (mem_filter.mp m).2
    have n := P.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    fin_cases i <;> simp [a]; grind
  refine ⟨a,by intro v; unfold a; split <;> decide,?_,?_⟩
  · intro e m
    obtain ⟨k,s⟩ := mem_inside.mp m
    obtain ⟨x,hx,y,hy,ne⟩ := col e (mem_del.mpr ⟨k,fun t =>
      notMem_erase _ _ (mem_filter.mp (s t)).1⟩)
    let i : Fin 2 := ⟨a x,by unfold a; split <;> decide⟩
    refine ⟨x,hx,y,hy,fun w => ne ?_⟩
    have eq := ((rep x (s hx) i).mp rfl).trans ((rep y (s hy) i).mp w.symm).symm
    exact congrArg Fin.val (f.injective eq)
  intro i x m l w
  have z := (rep x m i).mp w
  apply fit ⟨c x,bd x⟩ x _ rfl
  exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp m).1).1,by change x ∈ N (g x); rwa [z]⟩

theorem split (r : Compatible Q P T) (can : Can E (ends P ∪ ends T) N 4 h) :
    ∃ A B, State E Q N P T h A B := by
  obtain ⟨c,b,d,f,u,l⟩ := can
  refine ⟨_,_,r,?_,?_,assign b d l P,assign b d l T⟩
  · ext v
    have k := mem_union.mp (u ⟨c v,b v⟩)
    simp only [slot,mem_union,mem_filter]
    tauto
  rw [disjoint_left]
  exact fun _ x y => disjoint_left.mp r.dis (mem_filter.mp x).2 (mem_filter.mp y).2

theorem seed (b : Four E Q N) : ∃ P T h A B, State E Q N P T h A B := by
  obtain ⟨h,c,t,d,f,u,l⟩ := b.exists_can
  let P := pairOf (f 0) (f 1) (f.injective.ne (by decide))
  let T := pairOf (f 2) (f 3) (f.injective.ne (by decide))
  have r : Compatible Q P T := by
    constructor
    · intro i; fin_cases i <;> simp [P,u]
    · intro i; fin_cases i <;> simp [T,u]
    intro i j; fin_cases i <;> fin_cases j <;> simp [P,T,f.injective.eq_iff]
  have m : Can E (ends P ∪ ends T) N 4 h :=
    ⟨c,t,d,f,fun i => by fin_cases i <;> simp [P,T],l⟩
  obtain ⟨A,B,s⟩ := split r m
  exact ⟨P,T,h,A,B,s⟩
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Tone -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

def Proper (E : Finset (Finset V)) (c : V → ℕ) :=
  ∀ e ∈ E, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

theorem Tight.relax (t : Tight E Q N P U) (m : Near E N P U w)
    (n : w ∈ N (P 0)) : ∃ c : V → ℕ, (∀ v, c v < 2) ∧ Proper (inside E U) c ∧
    c w = 0 ∧ ∀ x ∈ U, x ∈ N (P 1) → c x = 0 := by
  obtain ⟨c,b,k,r⟩ := m.2
  obtain ⟨e,l,y,u⟩ := t.one_pin_edge m (onPins_iff.mpr ⟨0,n⟩)
  obtain ⟨hp,hn⟩ := pick_spec (t.wf _ (mem_inside.mp l).1) y
  let g := Function.update c w (1 - c (pick w e))
  have gw : g w = 1 - c (pick w e) := Function.update_self _ _ _
  have eq (v) (z : v ≠ w) : g v = c v := Function.update_of_ne z _ _
  have bd (v) : g v < 2 := by
    by_cases z : v = w
    · rw [z,gw]; omega
    rw [eq _ z]; exact b _
  have col : Proper (inside E U) g := by
    intro a ha
    by_cases wa : w ∈ a
    · rw [u _ ha wa]
      exact ⟨w,y,_,hp,by rw [gw,eq _ hn]; have := b (pick w e); omega⟩
    rw [← del_inside] at k
    obtain ⟨x,hx,z,hz,ne⟩ := k _ (mem_del.mpr ⟨ha,wa⟩)
    exact ⟨x,hx,z,hz,by rw [eq _ (by grind : x ≠ w),eq _ (by grind : z ≠ w)]; exact ne⟩
  have rest (i) (v) (h : v ∈ U) (a : v ∈ N (P i)) (z : v ≠ w) : g v ≠ i.val := by
    rw [eq _ z]
    exact r _ _ (mem_erase.mpr ⟨z,h⟩) a
  have same (i) (l : w ∈ N (P i)) : i = 0 :=
    P.injective (t.rows.sep _ (t.valid i) _ (t.valid 0) _ l n)
  refine ⟨g,bd,col,?_,?_⟩
  · by_contra ne
    refine t.fail ⟨g,bd,col,fun i v h a => ?_⟩
    by_cases z : v = w
    · subst v; rw [same _ a]; exact ne
    exact rest _ _ h a z
  intro x hx xp
  have j := rest _ _ hx xp (by rintro rfl; exact absurd (same _ xp) (by decide))
  have := bd x
  omega

variable [Fintype V]
theorem Opening.out (o : Opening E Q N P T U B) (w : V) : w ∉ U ↔ w ∈ B :=
  ⟨fun l => (mem_union.mp (show w ∈ U ∪ B by rw [o.cover]; simp)).resolve_left l,
    fun b => disjoint_right.mp o.dis b⟩

theorem Opening.tones (o : Opening E Q N P T U B) :
    ∃ c : V → ℕ, (∀ x, c x < 2) ∧ Proper (inside E U) c ∧
      ∀ i, ∀ x ∈ U, x ∈ N (P i) → x ∈ mark E N P U ∧ c x = 0 := by
  obtain ⟨w,m,r,s,n⟩ := o.pins 0
  obtain ⟨c,b,t,l,k⟩ := o.tight.relax (mem_mark.mp m) (by simp [n])
  refine ⟨c,b,t,?_⟩
  intro i x h p
  have uniq (v) (vB : v ∈ B) (y) (slot : N (P i) = {y,v}) (ht : x ∈ N (P i)) : x = y := by
    rw [slot] at ht
    exact (mem_insert.mp ht).resolve_right (by simp; rintro rfl; exact disjoint_left.mp o.dis h vB)
  obtain ⟨a,b',u,z,e⟩ := o.pins i
  refine ⟨by rwa [uniq _ z _ e p],?_⟩
  fin_cases i
  · have eq : x = w := by simpa [n,show x ≠ r by rintro rfl; exact disjoint_left.mp o.dis h s] using p
    rwa [eq]
  exact k x h p

omit [Fintype V] in
theorem Tight.flip (s : Tight E Q N P U) {c : V → ℕ} (bd : ∀ v, c v < 2)
    (proper : Proper (inside E U) c) :
    Proper (inside E U) (fun x => if x ∈ mark E N P U then 1 - c x else c x) := by
  intro e he
  obtain ⟨x,hx,y,hy,ne⟩ := proper e he
  refine ⟨x,hx,y,hy,?_⟩
  have eq : x ∈ mark E N P U ↔ y ∈ mark E N P U :=
    ⟨fun m => s.closed he hx (mem_mark.mp m) hy,fun m => s.closed he hy (mem_mark.mp m) hx⟩
  have := bd x
  have := bd y
  simp only [eq]
  split <;> omega
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Profile -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

structure Profile (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (c : V → ℕ) (u v : ℕ) : Prop where
  bd : ∀ x, c x < 4
  col : Proper E c
  sub : ends P ⊆ Q
  ne : u ≠ v
  reg : ∀ i ∈ Q, i ∉ ends P → (N i).image c = {u,v}
  exc : ∀ i ∈ ends P, u ∈ (N i).image c ∧ v ∉ (N i).image c

def joinColour (U : Finset V) (c d : V → ℕ) := fun x => if x ∈ U then c x else 2 + d x

variable [Fintype V]
theorem Opening.profile (o : Opening E Q N P T U B) {c d : V → ℕ} {u v : ℕ}
    (bd : ∀ x, c x < 2) (proper : Proper (inside E U) c)
    (eq : ∀ i, ∀ x ∈ U, x ∈ N (P i) → c x = u)
    (lt : ∀ x, d x < 2) (pr : Proper (inside E B) d)
    (pair : ({u,v} : Finset ℕ) = range 2) :
    Profile E Q N P (joinColour U c d) u v := by
  have n : u ≠ v := by rintro rfl; have := congrArg Finset.card pair; simp at this
  have lv : v < 2 := mem_range.mp (by rw [← pair]; simp)
  have onU (x) (m : x ∈ U) : joinColour U c d x = c x := ite_eq_left m
  have onB (x) (m : x ∈ B) : joinColour U c d x = 2 + d x := ite_eq_right ((o.out x).mpr m)
  refine ⟨?_,?_,o.pair.sub,n,?_,?_⟩
  · intro x; have := bd x; have := lt x; unfold joinColour; split <;> omega
  · intro e he
    by_cases s : e ⊆ U
    · obtain ⟨x,hx,y,hy,l⟩ := proper e (mem_inside.mpr ⟨he,s⟩)
      exact ⟨x,hx,y,hy,by rw [onU _ (s hx),onU _ (s hy)]; exact l⟩
    by_cases t : e ⊆ B
    · obtain ⟨x,hx,y,hy,l⟩ := pr e (mem_inside.mpr ⟨he,t⟩)
      exact ⟨x,hx,y,hy,by rw [onB _ (t hx),onB _ (t hy)]; omega⟩
    obtain ⟨x,m,l⟩ := not_subset.mp s
    obtain ⟨y,k,b⟩ := not_subset.mp t
    have yh : y ∈ U := by_contra fun h => b ((o.out _).mp h)
    exact ⟨x,m,y,k,by rw [onB _ ((o.out _).mp l),onU _ yh]; have := bd y; omega⟩
  · intro i m l
    obtain ⟨s,r⟩ := o.regular i m l
    rw [pair,← r c bd (by
      intro e h; exact proper _ (mem_inside.mpr ⟨(mem_inside.mp h).1,(mem_inside.mp h).2.trans sdiff_subset⟩))]
    exact image_congr (fun x hx => onU x (mem_sdiff.mp (s hx)).1)
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, P j = i := by
    rcases mem_insert.mp hi with e|e
    · exact ⟨0,e.symm⟩
    exact ⟨1,(mem_singleton.mp e).symm⟩
  obtain ⟨w,m,r,l,slots⟩ := o.pins j
  have wu := (mem_mark.mp m).1
  have we := eq j _ wu (by simp [slots])
  rw [slots,image_insert,image_singleton,onU _ wu,we,onB _ l]
  exact ⟨by simp,by simp; omega⟩

theorem Opening.alternate (o : Opening E Q N P T U B) :
    ∃ c d, Profile E Q N P c 0 1 ∧ Profile E Q N P d 1 0 ∧
      (∀ x, x ∉ mark E N P U → c x = d x) ∧ (∀ x ∈ U, c x < 2) ∧ (∀ x ∈ B, 2 ≤ c x) := by
  obtain ⟨l,b,p,t⟩ := o.tones
  obtain ⟨r,f,g,_⟩ := o.side
  let j := fun x => if x ∈ mark E N P U then 1 - l x else l x
  have b' (x) : j x < 2 := by unfold j; have := b x; split <;> omega
  refine ⟨_,_,o.profile b p (fun i x m u => (t i x m u).2) f g (by decide),
    o.profile b' (o.tight.flip b p) ?_ f g (by decide),?_,?_,?_⟩
  · intro i x m u
    simp [j,(t i x m u).1,(t i x m u).2]
  · intro x n; simp [joinColour,j,n]
  · intro x m; simp [joinColour,m,b]
  intro x m; simp [joinColour,(o.out _).mpr m]
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Match -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {u v : ℕ} {c d : V → ℕ}

theorem fitFour (rows : Rows Q N) (size : 4 ≤ Q.card) (n : u ≠ v)
    (m : i ∈ Q) (l : j ∈ Q) (ij : i ≠ j)
    (first : u ∉ (N i).image c) (second : v ∉ (N j).image c)
    (sub : I ⊆ Q) (k : 2 ≤ I.card)
    (reg : ∀ a ∈ I, (N a).image c ⊆ {u,v}) : Fit Q N 4 c := by
  let F := fun y : Fin 4 => Q.filter fun a => y.val ∉ (N a).image c
  have hall : ∀ S : Finset (Fin 4), S.card ≤ (S.biUnion F).card := by
    intro S
    have put (r) (hr : r ∈ Q) (a : Fin 4) (ha : a ∈ S) (p : a.val ∉ (N r).image c) :
        r ∈ S.biUnion F := mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hr,p⟩⟩
    have s := card_image_of_injective S Fin.val_injective
    by_cases t : 3 ≤ S.card
    · have h : Q ⊆ S.biUnion F := by
        intro r hr
        have w := card_image_le (s := N r) (f := c)
        have b := rows.size r hr
        obtain ⟨_,y,z⟩ := exists_mem_notMem_of_card_lt_card
          (show ((N r).image c).card < (S.image Fin.val).card by omega)
        obtain ⟨a,b,rfl⟩ := mem_image.mp y
        exact put r hr a b z
      exact (show S.card ≤ 4 by simpa using card_le_univ S).trans (size.trans (card_le_card h))
    by_cases h : S.image Fin.val ⊆ {u,v}
    · by_cases b : 2 ≤ S.card
      · have eq := eq_of_subset_of_card_le h (by rw [card_pair n,s]; exact b)
        obtain ⟨a,ha,r⟩ := mem_image.mp (show u ∈ S.image Fin.val by simp [eq])
        obtain ⟨z,hz,w⟩ := mem_image.mp (show v ∈ S.image Fin.val by simp [eq])
        exact le_trans (show S.card ≤ 2 by omega) (one_lt_card.mpr
          ⟨i,put i m a ha (by rwa [r]),j,put j l z hz (by rwa [w]),ij⟩)
      by_cases p : S.Nonempty
      · obtain ⟨a,ha⟩ := p
        have f : (S.biUnion F).Nonempty := by
          rcases mem_insert.mp (h (mem_image_of_mem Fin.val ha)) with r|r
          · exact ⟨i,put i m a ha (by rwa [r])⟩
          exact ⟨j,put j l a ha (by rwa [mem_singleton.mp r])⟩
        have := card_pos.mpr f; omega
      simp [not_nonempty_iff_eq_empty.mp p]
    obtain ⟨_,y,z⟩ := not_subset.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp y
    have b : I ⊆ S.biUnion F := fun r hr => put r (sub hr) a ha fun k => z (reg r hr k)
    exact le_trans (by omega) (card_le_card b)
  obtain ⟨f,k,l⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp hall
  exact ⟨⟨f,k⟩,fun i => (mem_filter.mp (l i)).1,fun a x m e =>
    (mem_filter.mp (l a)).2 (mem_image.mpr ⟨_,m,e⟩)⟩

theorem Profile.witness (b : Four E Q N) (s : Profile E Q N P c u v) (sub : I ⊆ Q)
    (k : 4 ≤ I.card) (m : j ∈ I) (l : j ∈ ends P) : ∃ x, Can E I N 4 x := by
  have n : 2 ≤ (I \ ends P).card := by
    have := card_le_card_sdiff_add_card (s := I) (t := ends P)
    rw [end_size] at this; omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (I \ ends P).card by omega)
  obtain ⟨t,z⟩ := mem_sdiff.mp hi
  obtain ⟨x,hx,r⟩ := mem_image.mp (show u ∈ (N i).image c by rw [s.reg i (sub t) z]; simp)
  have rows : Rows I (Drop N x) := by
    refine ⟨fun a h => (card_le_card (erase_subset _ _)).trans (b.rows.size _ (sub h)),?_⟩
    exact fun a h d m y g f => b.rows.sep _ (sub h) _ (sub m) _ (mem_erase.mp g).2 (mem_erase.mp f).2
  refine ⟨x,c,s.bd,fun e h => s.col e (mem_del.mp h).1,?_⟩
  apply fitFour rows k s.ne t m (by grind) _ _ sdiff_subset n
  · intro a e
    obtain ⟨p,q⟩ := mem_sdiff.mp e
    exact (image_mono c (erase_subset _ _)).trans (s.reg a (sub p) q).le
  · intro w
    obtain ⟨y,p,e⟩ := mem_image.mp w
    obtain ⟨ne,g⟩ := mem_erase.mp p
    have eq := eq_of_subset_of_card_le (show ({x,y} : Finset V) ⊆ N i from
      insert_subset hx (singleton_subset_iff.mpr g)) (by rw [card_pair ne.symm]; exact b.rows.size _ (sub t))
    have := s.reg i (sub t) z
    rw [← eq,image_insert,image_singleton,r,e] at this
    have := congrArg Finset.card this
    rw [card_pair s.ne] at this
    simp at this
  exact fun w => (s.exc j l).2 (image_mono c (erase_subset x _) w)
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Twins -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

theorem Tall.free (t : Tall E Q N x) (f : Four E Q N) : x ∉ Q.biUnion N := fun m =>
  absurd (f.low _ t.1 m) (by have := t.2; omega)

theorem Twins.not1 (d : Twins E Q N i y b) : y ∉ N i := fun m => (d.see _ m).2.1.1 rfl
theorem Twins.not2 (d : Twins E Q N i y b) : b ∉ N i := fun m => (d.see _ m).2.2.1 rfl

theorem Twins.edges (d : Twins E Q N i y b) (f : Four E Q N) {e : Finset V}
    (m : x ∈ N i) (k : e ∈ E) (l : x ∈ e) :
    ∃ v, e = {x,v} ∧ (v = y ∨ v = b ∨ (v ∈ N i ∧ x ≠ v)) := by
  obtain ⟨a,z,ne,s,g⟩ := d.slots
  obtain ⟨v,mv,hv⟩ : ∃ v ∈ N i, OAdj E x v := by
    rw [s] at m ⊢
    rcases mem_insert.mp m with rfl|r
    · exact ⟨z,by simp,g⟩
    rw [mem_singleton.mp r]; exact ⟨a,by simp,g.symm⟩
  obtain ⟨c,p,q⟩ := d.see _ m
  have n := f.low _ c (mem_biUnion.mpr ⟨i,d.row,m⟩)
  rw [deg,ite_eq_left (mem_biUnion.mpr ⟨i,d.row,m⟩)] at n
  have yv := show y ≠ v from fun t => d.not1 (t.symm ▸ mv)
  have bv := show b ≠ v from fun t => d.not2 (t.symm ▸ mv)
  have set : ∀ w ∈ ({y,b,v} : Finset V), ({x,w} : Finset V) ∈ E := by
    intro w t
    simp at t
    rcases t with rfl|rfl|rfl
    exacts [p.2,q.2,hv.2]
  obtain ⟨w,t,r⟩ := edges_at (by simp [p.1,q.1,hv.1]) set
    (by rw [card_insert_of_notMem (by simp [d.diff,yv]),card_pair bv]; omega) k l
  refine ⟨w,r,?_⟩
  simp at t
  have := hv.1; grind

theorem Twins.colour (d : Twins E Q N i y b) {c : V → ℕ}
    (p : Proper E c) {u : ℕ} (m : u ∈ (N i).image c) : c y ≠ u ∧ c b ≠ u := by
  obtain ⟨x,l,eq⟩ := mem_image.mp m
  obtain ⟨_,s,t⟩ := d.see x l
  exact ⟨eq ▸ (col_pair p s.2).symm,eq ▸ (col_pair p t.2).symm⟩

theorem Twins.tint (d : Twins E Q N i y b) (u v : ℕ) :
    ∃ c : V → ℕ, (∀ x ∈ N i, c x < 4 ∧ c x ≠ u ∧ c x ≠ v) ∧
      ∀ x ∈ N i, ∀ z ∈ N i, x ≠ z → c x ≠ c z := by
  have s := card_le_card_sdiff_add_card (s := range 4) (t := ({u,v} : Finset ℕ))
  have k := card_insert_le u ({v} : Finset ℕ)
  rw [card_singleton] at k
  rw [card_range] at s
  obtain ⟨r,m,t,n,l⟩ := one_lt_card.mp (show 1 < (range 4 \ {u,v}).card by omega)
  simp at m n
  obtain ⟨x,z,_,e,_⟩ := d.slots
  refine ⟨fun a => if a = x then r else t,fun a _ => ?_,?_⟩
  · dsimp only; split <;> assumption
  intro w h k j ne
  simp [e] at h j
  grind
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Retint -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {c : V → ℕ} {u v : ℕ}

theorem Profile.retint (s : Profile E Q N P c u v) (f : Four E Q N)
    (si : I ⊆ Q) (q : I.card ≤ 2) (m : i ∈ I) (l : j ∈ ends P) (jn : j ∉ I)
    (yn : y ∉ Q.biUnion N) (lt : u < 4)
    (pairs : ∀ a ∈ I, ∃ b, Twins E Q N a y b ∧ Tall E Q N b)
    (ok : ∀ e ∈ E, y ∈ e → Disjoint e (I.biUnion N) → ∃ z ∈ e, z ≠ y ∧ c z ≠ u) :
    False := by
  classical
  have : Nonempty V := ⟨i⟩
  choose! b twin high using pairs
  choose! g bd diff using fun a ha => (twin a ha).tint u (c (b a))
  let J := I.biUnion N
  have index (x) (hx : x ∈ J) : ∃ a ∈ I, x ∈ N a := mem_biUnion.mp hx
  choose! row mem hit using index
  let d := fun x => if x ∈ J then g (row x) x else if x = y then u else c x
  have off (x) (n : x ∉ Q.biUnion N) : x ∉ J := by
    intro p; exact n (mem_biUnion.mpr ⟨_,si (mem x p),hit x p⟩)
  have dy : d y = u := by simp [d,off _ yn]
  have eq (x) (n : x ∉ J) (p : x ≠ y) : d x = c x := by simp [d,n,p]
  have change (a) (ha : a ∈ I) (x) (hx : x ∈ N a) : d x = g a x := by
    have p : x ∈ J := mem_biUnion.mpr ⟨a,ha,hx⟩
    have r := f.rows.sep _ (si (mem _ p)) _ (si ha) _ (hit _ p) hx
    simp [d,p,r]
  have same (a) (ha : a ∈ Q) (an : a ∉ I) : (N a).image d = (N a).image c := by
    apply image_congr
    intro x hx
    have n : x ∉ J := fun t => an ((f.rows.sep _ (si (mem _ t)) _ ha _ (hit _ t) hx) ▸ mem _ t)
    exact eq _ n (fun t => yn (mem_biUnion.mpr ⟨a,ha,t ▸ hx⟩))
  have site (a) (ha : a ∈ I) (x) (hx : x ∈ N a) : d x < 4 ∧ d x ≠ u ∧ d x ≠ c (b a) := by
    rw [change a ha _ hx]; exact bd _ ha _ hx
  apply f.fail
  refine ⟨d,?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ J
    · exact (site _ (mem _ h) x (hit _ h)).1
    by_cases e : x = y
    · rw [e,dy]; exact lt
    rw [eq _ h e]; exact s.bd x
  · intro e he
    by_cases dis : Disjoint e J
    · by_cases ye : y ∈ e
      · obtain ⟨z,k,n,t⟩ := ok e he ye dis
        exact ⟨z,k,y,ye,by rw [eq _ (disjoint_left.mp dis k) n,dy]; exact t⟩
      obtain ⟨x,hx,w,hw,ne⟩ := s.col _ he
      exact ⟨x,hx,w,hw,by rw [eq _ (disjoint_left.mp dis hx) (by grind),
        eq _ (disjoint_left.mp dis hw) (by grind)]; exact ne⟩
    obtain ⟨x,xe,xm⟩ := not_disjoint_iff.mp dis
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp xm
    obtain ⟨z,rfl,r⟩ := (twin _ ha).edges f hx he xe
    refine ⟨x,by simp,z,by simp,?_⟩
    rcases r with rfl|rfl|⟨hz,ne⟩
    · rw [dy]; exact (site _ ha _ hx).2.1
    · rw [eq _ (off _ ((high a ha).free f)) (twin a ha).diff.symm]; exact (site _ ha _ hx).2.2
    rw [change _ ha _ hx,change _ ha _ hz]
    exact diff _ ha _ hx _ hz ne
  let K := Q \ (ends P ∪ I)
  have hK : 2 ≤ K.card := by
    have a := card_le_card_sdiff_add_card (s := Q) (t := ends P ∪ I)
    have w := card_union_le (ends P) I
    rw [end_size] at w
    have := f.size
    unfold K; omega
  refine fitFour f.rows (by have := f.size; omega) s.ne (si m) (s.sub l) (by grind)
    ?_ ?_ (show K ⊆ Q from sdiff_subset) hK ?_
  · intro r; obtain ⟨x,hx,k⟩ := mem_image.mp r
    exact (site _ m _ hx).2.1 k
  · rw [same j (s.sub l) jn]; exact (s.exc _ l).2
  intro a ha
  obtain ⟨p,n⟩ := mem_sdiff.mp ha
  simp at n
  rw [same _ p n.2,s.reg _ p n.1]
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Wing -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

theorem lastEdge (m : y ∉ I) (a : ∀ x ∈ I, ({y,x} : Finset V) ∈ E) (l : hdeg E y ≤ I.card + 1)
    {e e' : Finset V} (he : e ∈ E) (ye : y ∈ e) (de : Disjoint e I)
    (h : e' ∈ E) (k : y ∈ e') (d : Disjoint e' I) : e = e' := by
  have n := card_avoid_add_le m a
  exact card_le_one.mp (by omega : (E.filter fun g => y ∈ g ∧ Disjoint g I).card ≤ 1)
    _ (mem_filter.mpr ⟨he,ye,de⟩) _ (mem_filter.mpr ⟨h,k,d⟩)

theorem Wing.notG (w : Wing E Q N i y b g) (f : Four E Q N) : g ∉ N i :=
  fun m => w.fourth.free f (mem_biUnion.mpr ⟨_,w.row,m⟩)

theorem Wing.neigh (w : Wing E Q N i y b g) (f : Four E Q N) :
    y ∉ Q.biUnion N ∧ ∀ z, OAdj E y z → z ∈ N i ∨ z = b ∨ z = g := by
  obtain ⟨x,a,xa,slots,_⟩ := w.slots
  have xm : x ∈ N i := by simp [slots]
  have am : a ∈ N i := by simp [slots]
  have d := w.not2
  have e := w.notG f
  obtain ⟨m,l⟩ := four_seen w.low xa (show x ≠ b by grind) (show x ≠ g by grind)
    (show a ≠ b by grind) (show a ≠ g by grind) w.distinct
    (w.see x xm).2.1.symm (w.see a am).2.1.symm w.yb w.yg
  exact ⟨m,fun z h => by have := l z h; grind⟩

theorem Wing.forced (w : Wing E Q N i y b g) (f : Four E Q N) {c : V → ℕ} {u v : ℕ}
    (s : Profile E Q N P c u v) (n : i ∉ ends P) (lt : u < 4) : c g = u := by
  by_contra nu
  have nb := (w.colour s.col (show u ∈ (N i).image c by rw [s.reg i w.row n]; simp)).2
  have ny := (w.neigh f).1
  have a := end_mem P 0
  apply s.retint f (singleton_subset_iff.mpr w.row) (by simp) (mem_singleton_self i) a
    (by simp; grind) ny lt
  · intro j h
    rw [mem_singleton.mp h]; exact ⟨b,w.toTwins,w.high⟩
  intro e h k d
  rw [singleton_biUnion] at d
  by_cases be : b ∈ e
  · exact ⟨b,be,w.diff.symm,nb⟩
  let I := insert b (N i)
  have sub (x) (m : x ∈ I) : ({y,x} : Finset V) ∈ E := by
    rcases mem_insert.mp m with rfl|l
    · exact w.yb.2
    exact (w.see _ l).2.1.symm.2
  have l : hdeg E y ≤ I.card + 1 := by
    obtain ⟨x,z,t,r,_⟩ := w.slots
    unfold I
    rw [card_insert_of_notMem w.not2,r,card_pair t]
    exact (base_le _ _ _ _).trans w.low.2.le
  have ym : y ∉ I := by simp [I,w.diff,w.not1]
  have gm : g ∉ I := by simp [I,w.distinct.symm,w.notG f]
  have eq := lastEdge ym sub l h k (disjoint_insert_right.mpr ⟨be,d⟩) w.yg.2
    (mem_insert_self _ _) (by simp [ym,gm])
  exact ⟨g,by rw [eq]; simp,w.yg.1.symm,nu⟩

variable [Fintype V]
theorem Opening.locate (o : Opening E Q N P T U B) (f : Four E Q N)
    (w : Wing E Q N i y b g) (n : i ∉ ends P) :
    y ∈ B ∧ b ∈ B ∧ g ∈ mark E N P U := by
  obtain ⟨c,d,p,q,e,l,_⟩ := o.alternate
  have out (a) (m : a < 2) : c y ≠ a ∧ c b ≠ a := w.colour p.col (by
    rw [p.reg i w.row n]; simp; omega)
  have g1 := w.forced f p n (by decide)
  have g2 := w.forced f q n (by decide)
  exact ⟨(o.out _).mp (fun t => (out _ (l y t)).1 rfl),
    (o.out _).mp (fun t => (out _ (l b t)).2 rfl),
    by_contra fun m => by have := e _ m; omega⟩
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Peak -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

theorem Peak.ban (p : Peak E Q N P) (f : Four E Q N) {c : V → ℕ}
    (s : Profile E Q N T c 0 1) (n : ends P ≠ ends T) : False := by
  obtain ⟨y,a,b,h,m,l,d,e,r,t⟩ := p
  have rows : ends P ⊆ Q := insert_subset d.row (singleton_subset_iff.mpr e.row)
  have pairs (i) (hi : i ∈ ends P) : ∃ z, Twins E Q N i y z ∧ Tall E Q N z := by
    rcases mem_insert.mp hi with hi|hi
    · rw [hi]; exact ⟨a,d,m⟩
    rw [mem_singleton.mp hi]; exact ⟨b,e,l⟩
  obtain ⟨j,jt,jn⟩ := not_subset.mp (show ¬ ends T ⊆ ends P from
    fun u => n (eq_of_subset_of_card_le u (by rw [end_size,end_size])).symm)
  let I := (ends P).biUnion N
  have no (x) (k : Tall E Q N x) : x ∉ I := by
    intro w; obtain ⟨i,u,v⟩ := mem_biUnion.mp w
    exact k.free f (mem_biUnion.mpr ⟨_,rows u,v⟩)
  have sy := no _ h
  have sa := no _ m
  have sb := no _ l
  have count (i z) (w : Twins E Q N i y z) : (N i).card = 2 := by
    obtain ⟨x,w,q,v,_⟩ := w.slots; rw [v,card_pair q]
  have dis : Disjoint (N (P 0)) (N (P 1)) := disjoint_left.mpr
    fun x u v => absurd (P.injective (f.rows.sep _ d.row _ e.row x u v)) (by decide)
  have sz : I.card = 4 := by
    have eq : I = N (P 0) ∪ N (P 1) := by ext; simp [I,ends]
    rw [eq,card_union_of_disjoint dis,count _ _ d,count _ _ e]
  have see (x) (z : x ∈ I) : ({y,x} : Finset V) ∈ E := by
    obtain ⟨i,u,v⟩ := mem_biUnion.mp z
    obtain ⟨_,w,_⟩ := pairs i u
    exact (w.see x v).2.1.symm.2
  apply s.retint f rows (end_size P).le (end_mem P 0) jt jn (h.free f) (by decide) pairs
  intro g u k w
  have z : hdeg E y ≤ I.card + 1 := by rw [sz]; exact (base_le _ _ _ _).trans h.2.le
  rw [lastEdge sy see z u k w t (mem_insert_self _ _) (by simp [sy,sa,sb])]
  by_cases np : P 0 ∈ ends T
  · have np' : P 1 ∉ ends T := fun nn => n (eq_of_subset_of_card_le
      (insert_subset np (singleton_subset_iff.mpr nn) : ends P ⊆ ends T) (by rw [end_size,end_size]))
    exact ⟨b,by simp,e.diff.symm,(e.colour s.col (by rw [s.reg _ e.row np']; simp)).2⟩
  exact ⟨a,by simp,d.diff.symm,(d.colour s.col (by rw [s.reg _ d.row np]; simp)).2⟩

variable [Fintype V]
omit [Fintype V] in
theorem Compatible.rotate (r : Compatible Q P T) :
    ∃ P' T', Compatible Q P' T' ∧ ends P' ∪ ends T' = ends P ∪ ends T ∧
      ends P ≠ ends P' ∧ ends P ≠ ends T' := by
  let R := pairOf (P 0) (T 0) (r.diff 0 0)
  let S := pairOf (P 1) (T 1) (r.diff 1 1)
  have u := P.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have v := T.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  refine ⟨R,S,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp [R,r.fst,r.snd]
  · intro i; fin_cases i <;> simp [S,r.fst,r.snd]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [R,S,u,v,r.diff,r.swap.diff]
  · ext; simp [R,S,ends_pairOf]; simp [ends]; tauto
  · intro eq
    have m := end_mem P 1
    rw [eq] at m
    simp [R,u.symm,r.diff] at m
  intro eq
  have m := end_mem P 0
  rw [eq] at m
  simp [S,u,r.diff] at m

theorem LastStep.clear (l : LastStep E Q N) (f : Four E Q N)
    (o : Opening E Q N P T U B) : ¬ Peak E Q N P := by
  intro k
  obtain ⟨c,d,s,_⟩ := o.alternate
  obtain ⟨R,S,p,e,x,y⟩ := o.pair.rotate
  have a := o.pair
  have sz : (ends P ∪ ends T).card = 4 := by rw [card_union_of_disjoint a.dis,end_size,end_size]
  obtain ⟨v,r⟩ := s.witness f (union_subset a.sub a.swap.sub) sz.ge
    (mem_union_left _ (end_mem P 0)) (end_mem _ _)
  rw [← e] at r
  obtain ⟨C,D,b⟩ := split p r
  rcases l b with ⟨_,_,w,_⟩|⟨_,_,w,_⟩
  · obtain ⟨_,_,z,_⟩ := w.alternate; exact k.ban f z x
  obtain ⟨_,_,z,_⟩ := w.alternate; exact k.ban f z y
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Groups -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

theorem Wing.unique (f : Four E Q N) (w : Wing E Q N i y b g)
    (z : Wing E Q N i x a h) : g = h := by
  obtain ⟨u,v,n,e,d⟩ := w.slots
  have m : u ∈ N i := by simp [e]
  have off := (z.neigh f).1
  have n1 := (z.see u m).2.1
  obtain ⟨k,l,s⟩ := w.edges f m n1.2 (mem_insert_self _ _)
  have eq := pair_right_inj l n1.1.symm
  subst k
  have same : x = y := by
    rcases s with q|q|q
    · exact q
    · subst x; have := w.high.2; have := z.low.2; omega
    exact (off (mem_biUnion.mpr ⟨_,w.row,q.1⟩)).elim
  subst x
  have z1 := (w.neigh f).2 _ z.yg
  have z2 := (w.neigh f).2 _ z.yb
  have x1 := z.notG f
  have x2 := z.not2
  have k := z.distinct
  rcases z1 with t|t|t
  · exact (x1 t).elim
  · have : b ≠ h := by
      obtain ⟨d,l,s⟩ := z.edges f m (w.see _ m).2.2.2 (mem_insert_self _ _)
      have eq := pair_right_inj l (w.see _ m).2.2.1.symm
      subst d
      have := w.diff
      have := w.not2
      grind
    exact (this t.symm).elim
  exact t.symm

theorem Wing.distinct_low (f : Four E Q N) (w : Wing E Q N i y b g)
    (z : Wing E Q N j y a h) : i = j := by
  obtain ⟨x,v,n,s,d⟩ := z.slots
  have m : x ∈ N j := by simp [s]
  have p := (w.neigh f).2 _ (z.see _ m).2.1.symm
  have t : x ∈ Q.biUnion N := mem_biUnion.mpr ⟨_,z.row,m⟩
  have eq : x ∈ N i := by
    have := w.high.free f
    have := w.fourth.free f
    grind
  exact f.rows.sep _ w.row _ z.row x eq m

open Classical in
noncomputable def group (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (g : V) :=
  Q.filter fun i => ∃ y b, Wing E Q N i y b g

theorem group_iff : i ∈ group E Q N g ↔ ∃ y b, Wing E Q N i y b g := by
  classical
  exact ⟨fun m => (mem_filter.mp m).2,fun m => by
    obtain ⟨y,b,w⟩ := m; exact mem_filter.mpr ⟨w.row,y,b,w⟩⟩

theorem group_size (f : Four E Q N) (t : Tall E Q N g) : (group E Q N g).card ≤ 5 := by
  classical
  have : Nonempty V := ⟨g⟩
  choose! y b w using fun i (m : i ∈ group E Q N g) => group_iff.mp m
  let S := group E Q N g
  have u : Set.InjOn y ↑S := by
    intro i hi j hj eq
    exact (w i hi).distinct_low f (eq.symm ▸ w j hj)
  have n : g ∉ S.image y := by
    intro m
    obtain ⟨i,hi,eq⟩ := mem_image.mp m
    exact (w i hi).yg.1 eq
  have a (x) (m : x ∈ S.image y) : ({g,x} : Finset V) ∈ E := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp m
    exact (w i hi).yg.symm.2
  have l := card_le_hdeg n a
  rw [card_image_of_injOn u] at l
  exact l.trans ((base_le _ _ _ _).trans t.2.le)

structure TwoGroups (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (P : Fin 2 ↪ V)
    (a b : V) : Prop where
  left : P 0 ∈ group E Q N a
  right : P 1 ∈ group E Q N b
  all : ∀ {i g}, i ∈ group E Q N g → g = a ∨ g = b

variable [Fintype V]
theorem Situated.groups (f : Four E Q N) (o : Opening E Q N P T U B)
    (s : Situated E Q N P U B) : ∃ a b, TwoGroups E Q N P a b := by
  obtain ⟨a,b,u,v,k⟩ := s
  refine ⟨a,b,group_iff.mpr u,group_iff.mpr v,?_⟩
  intro i g m
  obtain ⟨y,z,w⟩ := group_iff.mp m
  by_cases n : i ∈ ends P
  · rcases mem_insert.mp n with t|t
    · obtain ⟨_,_,l⟩ := u
      subst i; exact .inl (w.unique f l)
    obtain ⟨_,_,l⟩ := v
    rw [mem_singleton.mp t] at w
    exact .inr (w.unique f l)
  obtain ⟨p,q,r⟩ := o.locate f w n
  exact k i w.row n y z g w p q r
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Count -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable [Fintype V]
theorem LastStep.play (l : LastStep E Q N) (f : Four E Q N)
    (p : Compatible Q P T) (can : ∃ h, Can E (ends P ∪ ends T) N 4 h) :
    ∃ R a b, (R = P ∨ R = T) ∧ TwoGroups E Q N R a b := by
  have side {P T : Fin 2 ↪ V} (e : FinishAt E Q N P T) : ∃ a b, TwoGroups E Q N P a b := by
    obtain ⟨U,B,o,k⟩ := e
    exact Situated.groups f o (k.resolve_left (l.clear f o))
  obtain ⟨h,c⟩ := can
  obtain ⟨A,B,r⟩ := split p c
  rcases l r with k|k
  · obtain ⟨a,b,g⟩ := side k; exact ⟨P,a,b,.inl rfl,g⟩
  obtain ⟨a,b,g⟩ := side k; exact ⟨T,a,b,.inr rfl,g⟩

theorem LastStep.four (l : LastStep E Q N) (f : Four E Q N)
    {c : V → ℕ} (s : Profile E Q N P c 0 1)
    (m : i ∈ ends P) (jQ : j ∈ Q) (kQ : k ∈ Q) (rQ : r ∈ Q)
    (ij : i ≠ j) (ik : i ≠ k) (ir : i ≠ r) (jk : j ≠ k) (jr : j ≠ r) (kr : k ≠ r) :
    ∃ R a b, (ends R = {i,j} ∨ ends R = {k,r}) ∧ TwoGroups E Q N R a b := by
  let S := pairOf i j ij
  let T := pairOf k r kr
  have iQ := s.sub m
  have p : Compatible Q S T := by
    constructor
    · intro u; fin_cases u <;> simp [S,iQ,jQ]
    · intro u; fin_cases u <;> simp [T,kQ,rQ]
    intro u v; fin_cases u <;> fin_cases v <;> simp [S,T,ik,ir,jk,jr]
  have sz : (ends S ∪ ends T).card = 4 := by rw [card_union_of_disjoint p.dis,end_size,end_size]
  have q := s.witness f (union_subset p.sub p.swap.sub) sz.ge (show i ∈ ends S ∪ ends T by simp [S]) m
  obtain ⟨R,a,b,u,d⟩ := l.play f p q
  refine ⟨R,a,b,?_,d⟩
  rcases u with rfl|rfl
  · exact .inl (ends_pairOf ij)
  exact .inr (ends_pairOf kr)

theorem LastStep.limit (l : LastStep E Q N) (f : Four E Q N)
    {c : V → ℕ} (s : Profile E Q N P c 0 1)
    (m : i ∈ ends P) (n : i ∉ group E Q N b) (v : x ∈ group E Q N b) :
    (Q \ group E Q N b).card ≤ 3 := by
  let S := Q \ group E Q N b
  have im : i ∈ S := mem_sdiff.mpr ⟨s.sub m,n⟩
  by_contra! big
  have len := card_erase_add_one im
  change 3 < S.card at big
  obtain ⟨j,k,r,mj,mk,mr,jk,jr,kr⟩ := two_lt_card_iff.mp (show 2 < (S.erase i).card by omega)
  obtain ⟨ji,p⟩ := mem_erase.mp mj
  obtain ⟨ki,q⟩ := mem_erase.mp mk
  obtain ⟨ri,t⟩ := mem_erase.mp mr
  have u : S ⊆ Q := sdiff_subset
  obtain ⟨R,a,d,z,w⟩ := l.four f s m (u p) (u q) (u t) ji.symm ki.symm ri.symm jk jr kr
  have sub : ends R ⊆ S := by
    rcases z with h|h
    · rw [h]; exact insert_subset im (singleton_subset_iff.mpr p)
    rw [h]; exact insert_subset q (singleton_subset_iff.mpr t)
  rcases w.all v with rfl|rfl
  · exact (mem_sdiff.mp (sub (end_mem R 0))).2 w.left
  exact (mem_sdiff.mp (sub (end_mem R 1))).2 w.right

theorem LastStep.count (l : LastStep E Q N) (f : Four E Q N)
    {c : V → ℕ} (s : Profile E Q N P c 0 1) (w : TwoGroups E Q N P a b) : False := by
  have size := f.size
  let L := group E Q N a
  let R := group E Q N b
  have m := end_mem P 0
  have n := end_mem P 1
  have distinct := P.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  by_cases ab : a = b
  · obtain ⟨y,d,t⟩ := group_iff.mp w.left
    have d0 : P 0 ∈ L := w.left
    have d1 : P 1 ∈ L := by unfold L; rw [ab]; exact w.right
    have k : L.card ≤ 5 := group_size f t.fourth
    have len := card_le_card_sdiff_add_card (s := Q) (t := L)
    obtain ⟨j,p,r,q,jr⟩ := one_lt_card.mp (show 1 < (Q \ L).card by omega)
    obtain ⟨u,x⟩ := mem_sdiff.mp p
    obtain ⟨v,z⟩ := mem_sdiff.mp q
    obtain ⟨A,g,h,eq,o⟩ := l.four f s m u (s.sub n) v (by grind) distinct (by grind)
      (by grind) jr (by grind)
    have sub : ends A ⊆ L := by
      have ga : g = a := by have := w.all o.left; grind
      have ha : h = a := by have := w.all o.right; grind
      unfold L
      exact insert_subset (ga ▸ o.left) (singleton_subset_iff.mpr (ha ▸ o.right))
    rcases eq with t|t
    · exact x (sub (by rw [t]; simp))
    exact z (sub (by rw [t]; simp))
  have dis : Disjoint L R := by
    rw [disjoint_left]
    intro i p q
    obtain ⟨_,_,u⟩ := group_iff.mp p
    obtain ⟨_,_,v⟩ := group_iff.mp q
    exact ab (u.unique f v)
  have k := l.limit f s m (disjoint_left.mp dis w.left) w.right
  have t := l.limit f s n (disjoint_right.mp dis w.right) w.left
  have sub : Q ⊆ (Q \ L) ∪ (Q \ R) := by
    intro x hx
    by_cases h : x ∈ L
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,disjoint_left.mp dis h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact (show 6 < Q.card from size).not_ge
    ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add t k)))
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Replace -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

def replaceRow (P : Fin 2 ↪ V) (j : Fin 2) (i : V) (np : i ∉ ends P) : Fin 2 ↪ V where
  toFun a := if a = j then i else P a
  inj' := by
    intro a b e
    dsimp only at e
    split_ifs at e with h k k
    · exact h.trans k.symm
    · exact (np (e ▸ end_mem P b)).elim
    · exact (np (e ▸ end_mem P a)).elim
    exact P.injective e

theorem replace_apply (j : Fin 2) (np : i ∉ ends P) (a : Fin 2) :
    replaceRow P j i np a = if a = j then i else P a := rfl

theorem Compatible.replace (pair : Compatible Q P T) (j : Fin 2) (hi : i ∈ Q)
    (np : i ∉ ends P) (nt : i ∉ ends T) : Compatible Q (replaceRow P j i np) T := by
  refine ⟨fun a => ?_,pair.snd,fun a b => ?_⟩
  · rw [replace_apply]; split; exact hi; exact pair.fst a
  rw [replace_apply]; split
  · exact fun e => nt (by rw [e]; exact end_mem _ _)
  exact pair.diff a b

variable [Fintype V]
theorem stateAt (pair : Compatible Q P T) (cov : U ∪ B = univ)
    (dis : Disjoint U B) (side : Side E N T B) (m : x ∈ mark E N P U) :
    State E Q N P T x (U.erase x) B := by
  obtain ⟨l,r⟩ := mem_mark.mp m
  refine ⟨pair,?_,dis.mono_left (erase_subset _ _),r,side⟩
  rw [← cov,erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp dis l)]

theorem absent (b : Four E Q N) (pair : Compatible Q P T) (cov : U ∪ B = univ)
    (dis : Disjoint U B) (side : Side E N T B)
    (hi : i ∈ Q) (np : i ∉ ends P) (nt : i ∉ ends T) : Disjoint (N i) (mark E N P U) := by
  rw [disjoint_left]
  intro x m h
  have s := stateAt pair cov dis side h
  rcases s.hole_pin b (mem_biUnion.mpr ⟨i,hi,m⟩) with a|a
  · obtain ⟨j,z⟩ := onPins_iff.mp a
    exact np (by rw [b.rows.sep _ hi _ (pair.fst _) x m z]; exact end_mem _ _)
  obtain ⟨j,z⟩ := onPins_iff.mp a
  exact nt (by rw [b.rows.sep _ hi _ (pair.snd _) x m z]; exact end_mem _ _)

theorem noReplace (b : Four E Q N) (pair : Compatible Q P T) (cov : U ∪ B = univ)
    (dis : Disjoint U B) (side : Side E N T B) (t : Tight E Q N P U)
    (hi : i ∈ Q) (np : i ∉ ends P) (nt : i ∉ ends T)
    {j : Fin 2} (m : w ∈ mark E N P U) (n : w ∈ N (P j))
    (c : Side E N (replaceRow P j i np) (U.erase w)) : False := by
  let R := replaceRow P j i np
  have r : Compatible Q R T := pair.replace j hi np nt
  have off : w ∉ onPins N R := by
    intro he
    obtain ⟨a,l⟩ := onPins_iff.mp he
    rw [show R a = _ from replace_apply j np a] at l
    split at l
    · exact disjoint_left.mp (absent b pair cov dis side hi np nt) l m
    rename_i an
    exact an (P.injective (b.rows.sep _ (pair.fst _) _ (pair.fst _) _ l n))
  have k := t.eq w (mem_mark.mp m)
  rw [rank,pin,ite_eq_left (onPins_iff.mpr ⟨j,n⟩)] at k
  have d : rank E N R U w < 2 := by rw [rank,pin,ite_eq_right off]; omega
  have u := side_restore b.wf b.rows r.fst c d
  exact b.fail (combine r u side (Subset.refl _) (fun _ _ => by rw [cov]; exact subset_univ _)
    (fun _ _ => Subset.rfl) (fun _ _ => by rw [cov]; exact subset_univ _) dis)

theorem no_pin (b : Four E Q N) (pair : Compatible Q P T) (cov : U ∪ B = univ)
    (dis : Disjoint U B) (side : Side E N T B) (t : Tight E Q N P U)
    {i : V} (hi : i ∈ Q) (np : i ∉ ends P) (nt : i ∉ ends T) (nb : N i ⊆ B) :
    Disjoint (mark E N P U) (onPins N P) := by
  rw [disjoint_left]
  intro w m n
  obtain ⟨j,l⟩ := onPins_iff.mp n
  apply noReplace b pair cov dis side t hi np nt m l
  obtain ⟨c,a,g,f⟩ := (mem_mark.mp m).2
  refine ⟨c,a,g,?_⟩
  intro r v h z
  rw [replace_apply] at z
  split at z
  · exact (disjoint_left.mp dis (mem_erase.mp h).2 (nb z)).elim
  exact f r v h z
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Spare -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable [Fintype V]
theorem spare (b : Four E Q N) (pair : Compatible Q P T) (cov : U ∪ B = univ)
    (dis : Disjoint U B) (side : Side E N T B) (t : Tight E Q N P U)
    (mix : ∀ i, ∃ w ∈ mark E N P U, w ∈ N (P i))
    (hi : i ∈ Q) (np : i ∉ ends P) (nt : i ∉ ends T) {c : V → ℕ}
    (bd : ∀ x, c x < 2)
    (col : ∀ e ∈ inside E (U \ mark E N P U), ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y)
    (fit : ∀ j, ∀ x ∈ U \ mark E N P U, x ∈ N (P j) → c x ≠ j.val) :
    (N i).card = 2 ∧ N i ⊆ U \ mark E N P U ∧ (N i).image c = range 2 := by
  let J := U \ mark E N P U
  have all : range 2 ⊆ (N i ∩ J).image c := by
    intro a ha
    let j : Fin 2 := ⟨a,mem_range.mp ha⟩
    by_contra no
    obtain ⟨w,m,n⟩ := mix j
    apply noReplace b pair cov dis side t hi np nt m n
    obtain ⟨g,l,u,r⟩ := (mem_mark.mp m).2
    let d := fun v => if v ∈ mark E N P U then g v else c v
    refine ⟨d,fun x => by unfold d; split; exact l _; exact bd _,?_,?_⟩
    · intro e k
      obtain ⟨he,s⟩ := mem_inside.mp k
      by_cases h : Disjoint e (mark E N P U)
      · obtain ⟨x,hx,y,hy,ne⟩ := col e (mem_inside.mpr ⟨he,fun x t =>
          mem_sdiff.mpr ⟨(mem_erase.mp (s t)).2,disjoint_left.mp h t⟩⟩)
        exact ⟨x,hx,y,hy,by simp [d,disjoint_left.mp h hx,disjoint_left.mp h hy,ne]⟩
      obtain ⟨v,p,q⟩ := not_disjoint_iff.mp h
      have sub := t.closed (mem_inside.mpr ⟨he,s.trans (erase_subset _ _)⟩) p (mem_mark.mp q)
      obtain ⟨x,hx,y,hy,ne⟩ := u _ k
      exact ⟨x,hx,y,hy,by simp [d,sub hx,sub hy,ne]⟩
    intro k v hv nv
    rw [replace_apply] at nv
    split at nv
    · rename_i eq
      subst k
      have l := disjoint_left.mp (absent b pair cov dis side hi np nt) nv
      simp only [d,ite_eq_right l]
      exact fun e => no (mem_image.mpr ⟨v,mem_inter.mpr ⟨nv,mem_sdiff.mpr ⟨(mem_erase.mp hv).2,l⟩⟩,e⟩)
    unfold d
    split
    · exact r _ _ hv nv
    exact fit _ v (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,‹_›⟩) nv
  have sz := (card_le_card all).trans card_image_le
  rw [card_range] at sz
  have n := b.rows.size i hi
  have eq := eq_of_subset_of_card_le (show N i ∩ J ⊆ N i from inter_subset_left) (n.trans sz)
  rw [eq] at all sz
  exact ⟨le_antisymm n sz,fun x hx => (mem_inter.mp (eq.symm ▸ hx : x ∈ N i ∩ J)).2,
    Subset.antisymm (image_subset_iff.mpr fun _ _ => mem_range.mpr (bd _)) all⟩

theorem unused_on (b : Four E Q N) (pair : Compatible Q P T) (cov : U ∪ B = univ)
    (dis : Disjoint U B) (side : Side E N T B) (t : Tight E Q N P U)
    (mix : ∀ i, ∃ w ∈ mark E N P U, w ∈ N (P i)) :
    ∀ i ∈ Q, i ∉ ends P → i ∉ ends T → (N i).card = 2 ∧ N i ⊆ U \ mark E N P U := by
  intro i hi np nt
  obtain ⟨w,m,_⟩ := mix 0
  have s : U \ mark E N P U ⊆ U.erase w := by
    intro x hx; obtain ⟨l,n⟩ := mem_sdiff.mp hx; exact mem_erase.mpr ⟨by grind,l⟩
  obtain ⟨c,k,g,f⟩ := (mem_mark.mp m).2.mono s
  have a := spare b pair cov dis side t mix hi np nt k g f
  exact ⟨a.1,a.2.1⟩
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Regular -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable [Fintype V]
theorem make_opening (b : Four E Q N) (pair : Compatible Q P T) (cov : U ∪ B = univ)
    (dis : Disjoint U B) (side : Side E N T B) (t : Tight E Q N P U)
    (pins : ∀ i, ∃ w ∈ mark E N P U, ∃ r ∈ B, N (P i) = {w,r}) :
    Opening E Q N P T U B := by
  have mix (i) : ∃ w ∈ mark E N P U, w ∈ N (P i) := by
    obtain ⟨w,m,r,_,n⟩ := pins i
    exact ⟨w,m,by simp [n]⟩
  refine ⟨pair,cov,dis,side,t,pins,?_⟩
  intro i hi np
  obtain ⟨j,hj,l,n⟩ : ∃ j ∈ Q, j ∉ ends P ∧ j ∉ ends T := by
    have s := card_union_le (ends P) (ends T)
    rw [end_size,end_size] at s
    have := b.size
    obtain ⟨j,m,u⟩ := exists_mem_notMem_of_card_lt_card (show (ends P ∪ ends T).card < Q.card by omega)
    exact ⟨j,m,by simpa using u⟩
  obtain ⟨R,p,nt,c⟩ : ∃ R : Fin 2 ↪ V, Compatible Q P R ∧ i ∉ ends R ∧ Side E N R B := by
    by_cases it : i ∈ ends T
    · obtain ⟨k,e⟩ : ∃ k, T k = i := by
        rcases mem_insert.mp it with r|r
        · exact ⟨0,r.symm⟩
        exact ⟨1,(mem_singleton.mp r).symm⟩
      have su := (unused_on b pair cov dis side t mix _ hj l n).2
      have ne : i ≠ j := by grind
      refine ⟨replaceRow T k j n,(pair.swap.replace k hj n l).swap,?_,?_⟩
      · have other (a) : i ≠ replaceRow T k j n a := by
          rw [replace_apply]; split
          · exact ne
          exact fun h => ‹a ≠ k› (T.injective (h.symm.trans e.symm))
        simp [ends,other]
      obtain ⟨d,f,g,r⟩ := side
      refine ⟨d,f,g,?_⟩
      intro a x bx nx
      rw [replace_apply] at nx
      split at nx
      · exact (disjoint_left.mp dis (mem_sdiff.mp (su nx)).1 bx).elim
      exact r a x bx nx
    exact ⟨T,pair,it,side⟩
  refine ⟨(unused_on b p cov dis c t mix i hi np nt).2,?_⟩
  intro d bd g
  refine (spare b p cov dis c t mix hi np nt bd g ?_).2.2
  intro a x u s
  obtain ⟨w,m,r,z,e⟩ := pins a
  obtain ⟨xu,k⟩ := mem_sdiff.mp u
  rw [e] at s
  have ne := disjoint_left.mp dis xu
  simp at s
  grind
end Moon.InnerProof.Walk

end
