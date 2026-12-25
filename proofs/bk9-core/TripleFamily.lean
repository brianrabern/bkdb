import TripleMixed

/-! Edge ends in a family of background labels. See TRIANGLE_FAMILY.md.
The account records one label. Ports counted at a new vertex are
distinct ports, so a path middle contributes one, not two. -/

namespace TripleFamily
open Finset TripleMixed
variable {V : Type} [Fintype V]

/-- At a new endpoint, count available incidences and distinct ports
of one prospective blocker. The two charged tips or the one middle
at the endpoint are demand paths, unavailable to a background blocker. -/
def Reach (y m t : ℕ) (guard : Prop) (r : ℕ) : Prop :=
  r + y + m ≤ 4 ∧ (¬ guard → r + y + 2*m + t ≤ 4)

/-- The first enlargement of a path ending at another client's middle.
Only that other guard can contribute an old port. If it blocks,
retire it through this middle and add its tip, with one spare slot. -/
def Relay (y m t : V → ℕ) : Prop :=
  ∃ (w : V) (guard : Prop) (old fresh : ℕ),
    0 < y w ∧ Reach (y w) (m w) (t w) guard fresh ∧
    old ≤ 1 ∧ 3 ≤ old + fresh ∧
    (old = 1 → ∃ (rest last : ℕ), rest + fresh + y w ≤ 4 ∧ last ≤ 1 ∧
      3 ≤ rest + last)

/-- Either another demand path ends at a direct middle, in which
case its own initial cut needs two Y contacts at its middle, or we
can enlarge at a paired tip. Only the partner can contribute an
old guard port. With no other tips at middles, a fresh middle has
at most one guard port. Taking the partner inside leaves at most
one spare contact at each of the two old middles. -/
def FromTip (y m t : V → ℕ) : Prop :=
  (∃ z, 2 ≤ y z ∧ t z + y z + 2 ≤ 4) ∨
  ∃ (w : V) (guard : Prop) (old fresh : ℕ),
    0 < y w ∧ Reach (y w) (m w) (t w) guard fresh ∧
    old ≤ 1 ∧ 3 ≤ old + fresh ∧
    (guard → 0 < m w → fresh ≤ 1) ∧
    (guard → old = 1 → ∃ (rest left right : ℕ), rest + fresh + y w ≤ 4 ∧
      left ≤ 1 ∧ right ≤ 1 ∧ 3 ≤ rest + left + right)

def Shape (y m t : ℕ) : Prop :=
  (y = 1 ∧ m = 1 ∧ t = 0) ∨ (y = 2 ∧ m = 1 ∧ t = 0) ∨
  (y = 2 ∧ m = 0 ∧ t = 2)

/-- m counts direct middles. t,u,z count tips charged one, three,
zero respectively. The extra reservations are disjoint from the
charged vertices. Extension conditions are supplied by the board. -/
structure Account (V : Type) [Fintype V] where
  edges : ℕ
  pos : 0 < edges
  direct : ℕ
  doubles : ℕ
  stars : ℕ
  y : V → ℕ
  m : V → ℕ
  t : V → ℕ
  u : V → ℕ
  z : V → ℕ
  lock : V → ℕ
  ends : ∑ v, y v = 2 * edges
  paths : ∑ v, m v = direct
  cap : ∀ v, y v + 2*m v + t v + u v + z v ≤ 4
  one : ∀ v, t v > 0 → 2 ≤ y v
  three : ∀ v, u v > 0 → 3 ≤ y v
  zero : ∀ v, z v > 0 → 1 ≤ y v
  exclusive : ∀ v, lock v > 0 → lock v ≤ y v ∧ m v + t v + u v = 0
  ones : ∑ v, t v = ∑ v, if y v = 1 then m v else 0
  threes : ∑ v, u v = ∑ v, if y v = 0 then m v else 0
  reserve : 3*(doubles + stars) ≤ ∑ v, lock v
  tipOfNone : ∀ v, m v > 0 → y v = 0 → ∃ w, 0 < u w
  tipOfTwo : ∀ v, m v > 0 → 2 ≤ y v → ∃ w, 0 < z w
  viaMiddle : (∀ w, 0 < y w → Shape (y w) (m w) (t w)) → ∀ v, m v > 0 → z v > 0 → Relay y m t
  viaTip : (∀ w, 0 < y w → Shape (y w) (m w) (t w)) → ∀ v, m v > 0 → y v = 1 → FromTip y m t

namespace Account
variable (A : Account V)

def bill (v : V) := middle (A.y v) * A.m v + A.t v + 3*A.u v + A.lock v

theorem localCost (v : V) : A.bill v ≤ A.y v := by
  have := A.cap v
  exact local_bound _ _ _ _ _ (by omega) (A.one v) (A.three v) (A.exclusive v)

theorem cost :
    2*A.direct + (∑ v, A.u v) ≤ ∑ v, (middle (A.y v) * A.m v + A.t v + 3*A.u v) := by
  have atSite (v : V) :
      A.m v + A.m v = middle (A.y v) * A.m v + (if A.y v = 1 then A.m v else 0)
        + ((if A.y v = 0 then A.m v else 0) + (if A.y v = 0 then A.m v else 0)) := by
    by_cases h : A.y v = 0
    · simp [h,middle]
    by_cases k : A.y v = 1
    · simp [k,middle]
    have e : middle (A.y v) = 2 := by unfold middle; omega
    simp [e,k,h,Nat.succ_mul]
  have eq := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => atSite v)
  simp only [sum_add_distrib,A.paths,← A.ones,← A.threes] at eq
  simp [Nat.succ_mul,sum_add_distrib]
  omega

theorem ends_bound :
    2*A.direct + (∑ v, A.u v) + 3*(A.doubles + A.stars) ≤ 2*A.edges := by
  have all := sum_le_sum (s := univ) (fun v _ => A.localCost v)
  unfold bill at all
  rw [sum_add_distrib,A.ends] at all
  exact le_trans (Nat.add_le_add A.cost A.reserve) all

theorem shape_of_paid (y m t : ℕ) (pos : 0 < y) (cap : y + 2*m + t ≤ 4)
    (one : 0 < t → 2 ≤ y) (paid : middle y * m + t = y) : Shape y m t := by
  have : m = 0 ∨ m = 1 := by omega
  unfold Shape
  rcases this with rfl | rfl <;> simp [middle] at paid <;> omega

omit [Fintype V] in
theorem noRelay {y m t : V → ℕ} (shape : ∀ v, 0 < y v → Shape (y v) (m v) (t v))
    (trial : Relay y m t) : False := by
  obtain ⟨w,g,i,j,hw,⟨cap,_⟩,hi,h,step⟩ := trial
  have s := shape w hw
  unfold Shape at s
  obtain ⟨r,l,a,b,c⟩ := step (by omega)
  omega

theorem strict : A.direct + A.doubles + A.stars < A.edges := by
  classical
  by_contra! bad
  have all := sum_le_sum (s := univ) (fun v _ => A.localCost v)
  unfold bill at all
  rw [sum_add_distrib,A.ends] at all
  have := A.ends_bound
  have := A.cost
  have := A.reserve
  have exactSum : ∑ v, A.bill v = ∑ v, A.y v := by
    unfold bill
    rw [sum_add_distrib,A.ends]
    omega
  have small (f : V → ℕ) (v : V) : f v ≤ ∑ u, f u :=
    single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ v)
  have shape (v : V) (hv : 0 < A.y v) : Shape (A.y v) (A.m v) (A.t v) := by
    have sum := sum_le_sum (s := univ.erase v) (fun u _ => A.localCost u)
    have := add_sum_erase univ A.bill (mem_univ v)
    have := add_sum_erase univ A.y (mem_univ v)
    have := A.localCost v
    have e : A.bill v = A.y v := by omega
    have := small A.lock v
    have := small A.u v
    have := A.cap v
    unfold bill at e
    apply shape_of_paid _ _ _ hv (by omega) (A.one v)
    omega
  have noTwo (v : V) (hm : 0 < A.m v) (hy : 2 ≤ A.y v) : False := by
    obtain ⟨w,hw⟩ := A.tipOfTwo v hm hy
    have sw := shape w (A.zero w hw)
    have := A.cap w
    unfold Shape at sw
    exact noRelay shape (A.viaMiddle shape w (by omega) hw)
  obtain ⟨v,hv⟩ : ∃ v, 0 < A.m v := by
    by_contra! h
    have z : ∑ v, A.m v = 0 := sum_eq_zero (fun v _ => Nat.eq_zero_of_le_zero (h v))
    have := A.paths
    have := A.pos
    omega
  have hvy : A.y v = 1 := by
    by_cases he : A.y v = 0
    · obtain ⟨w,hw⟩ := A.tipOfNone v hv he
      have := small A.u w
      omega
    have : ¬ 2 ≤ A.y v := noTwo v hv
    omega
  rcases A.viaTip shape v hv hvy with ⟨z,hz,smallZ⟩ | ⟨w,g,i,j,hw,⟨cap,back⟩,hi,h,mid,step⟩
  · have sz := shape z (by omega)
    unfold Shape at sz
    exact noTwo z (by omega) hz
  have sw := shape w hw
  unfold Shape at sw
  have hg : g := by by_contra b; have := back b; omega
  have emp : A.m w = 0 := by
    by_contra! nz
    have := mid hg (by omega)
    omega
  obtain ⟨r,l,s,a,b,c,e⟩ := step hg (by omega)
  omega

end Account

/-- Pool the accounts without requiring that a path stay on one label
during its enlargements. For each exceptional path only its assigned
star is counted. -/
theorem family {I : Type} [Fintype I] (A : I → Account V)
    (F E B R : ℕ)
    (hf : ∑ i, (A i).direct = F) (he : ∑ i, (A i).doubles = E)
    (hb : ∑ i, (A i).stars = B) (hr : ∑ i, (A i).edges = R) :
    2*F + 3*(E+B) ≤ 2*R ∧ F+E+B + Fintype.card I ≤ R := by
  have h := sum_le_sum (s := univ) (fun i _ => (A i).ends_bound)
  have s := sum_le_sum (s := univ) (fun i _ =>
    Nat.succ_le_of_lt (A i).strict)
  simp [Nat.succ_mul, sum_add_distrib,hf,he,hb,hr] at h s
  omega

/-- Three trials with at most two units of common old room. The
alternative in which the same label meets all three has already
been removed by joining two trials. -/
theorem fork {L : Type} (a b c : L) (x y z : ℕ) (positive : 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z)
    (room : x ≤ 2 ∧ y ≤ 2 ∧ z ≤ 2)
    (ab : a ≠ b → x+y ≤ 2) (bc : b ≠ c → y+z ≤ 2) (ac : a ≠ c → x+z ≤ 2)
    (three : a ≠ b → b ≠ c → a ≠ c → x+y+z ≤ 2)
    (join : a = b → b = c → False) :
    x = 1 ∧ y = 1 ∧ z = 1 ∧ (a = b ∨ b = c ∨ a = c) := by
  by_cases h : a = b
  · have k : b ≠ c := join h
    have := bc k
    have := ac (h ▸ k)
    exact ⟨by omega,by omega,by omega,.inl h⟩
  have := ab h
  by_cases k : b = c
  · have := ac (by simpa [k] using h)
    exact ⟨by omega,by omega,by omega,.inr (.inl k)⟩
  have := bc k
  have eq : a = c := by by_contra t; have := three h k t; omega
  exact ⟨by omega,by omega,by omega,.inr (.inr eq)⟩

omit [Fintype V] in
/-- A star at the free end of a disjoint port cannot be the three
tips of a guard. The other port already meets the first two middles,
and would have to meet three more. -/
theorem noGuardStar (p : Finset V) (x y : V) (q : Fin 3 → V)
    (size : p.card ≤ 4) (hx : x ∈ p) (hy : y ∈ p) (xy : x ≠ y)
    (hits : ∀ i, q i ∈ p) (away : ∀ i, q i ≠ x ∧ q i ≠ y)
    (inj : Function.Injective q) : False := by
  classical
  have sub : univ.image q ⊆ (p.erase x).erase y := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_erase.mpr ⟨(away i).2,mem_erase.mpr ⟨(away i).1,hits i⟩⟩
  have c := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at c
  have := card_erase_add_one hx
  have := card_erase_add_one (mem_erase.mpr ⟨xy.symm,hy⟩)
  omega


/-- Two forced trials have the same old contact, hence their tips
coincide. The original path cannot use its middle there. -/
theorem sharedTip {W : Type} (t u x m w : W)
    (first : t = x) (second : u = x) (inside : x = m ∨ x = w)
    (cap : x = m → 2+2+1 ≤ (4:ℕ)) : t = w ∧ u = w := by
  have : x = w := inside.resolve_left (fun h => by have := cap h; omega)
  exact ⟨first.trans this,second.trans this⟩

/-- Read a charged star backwards. Its unique external edge leads
to the occupied middle. That middle fixes its guard path and tip,
where exactly one original path is available to charge. -/
theorem uniqueStars {P W : Type} (star q tip : P → W)
    (edge : ∀ p r, star p = star r → q p = q r)
    (path : ∀ p r, q p = q r → tip p = tip r)
    (last : ∀ p r, tip p = tip r → p = r) : Function.Injective star :=
  fun p r h => last p r (path p r (edge p r h))

/-- For a single board, treat every nonempty background as part of
the family. Each paid deletion of a split reduces the sum of the
edge counts by zero and increases the label count by one. -/
theorem oneBoard {I : Type} [Fintype I] (A : I → Account V)
    (a s k R : ℕ) (covered : 3*a ≤ 3*s + ∑ i, ((A i).direct + (A i).stars))
    (available : (∑ i, (A i).edges) + k + s ≤ R + Fintype.card I) :
    3*a + k ≤ R + 2*s := by
  have h := family A _ _ _ _ rfl rfl rfl rfl
  simp only [sum_add_distrib] at covered
  omega

/-- On boards one and two the mixed projections can take two clients
per selector. On board zero each deletion costs one unit of capacity.
Taking s=0 is the path case. -/
theorem threeBoards {I : Type} [Fintype I] (A : I → Account V)
    (a n k r s g dy p dx : ℕ)
    (total : 3*(a+n) ≤ 3*s + (2*a+n) + g+dy+p+dx +
      ∑ i, ((A i).direct + (A i).doubles + (A i).stars))
    (mono : p+dx ≤ 11*r) (proper : g ≤ 2*k) (pairCharge : 2*dy ≤ g)
    (available : (∑ i, (A i).edges) + k + s ≤ 6*k + Fintype.card I) :
    a+2*n ≤ 8*k + 11*r + 2*s := by
  have h := family A _ _ _ _ rfl rfl rfl rfl
  simp only [sum_add_distrib] at total
  omega

/-- If the deletion process would leave fewer than three demands,
the number of originally full labels is itself large enough. -/
theorem allSplits (a h R k : ℕ) (many : 4 ≤ a)
    (full : 5*h+k ≤ R)
    (stop : a ≤ h+2 ∨ ∃ s ≤ h, 3*a+k ≤ R+2*s) :
    3*a+k ≤ R+2*h := by
  rcases stop with short | ⟨s,hs,le⟩ <;> omega

/-- When the last pair tests would have too few demands, just
count the two boards on which all background labels are monochrome. -/
theorem manyMixed (a n k r : ℕ) (many : 2 ≤ k)
    (good : 3*n ≤ n + 2*a + 2*k + 10*r)
    (stop : a ≤ k+3 ∨ ∃ s ≤ k, a+2*n ≤ 8*k+11*r+2*s) :
    a+2*n ≤ 10*k+11*r := by
  rcases stop with short | ⟨s,hs,le⟩ <;> omega

#print axioms Account.strict
#print axioms family
#print axioms fork
#print axioms noGuardStar
#print axioms uniqueStars
#print axioms oneBoard
#print axioms threeBoards
#print axioms allSplits
#print axioms manyMixed
end TripleFamily
