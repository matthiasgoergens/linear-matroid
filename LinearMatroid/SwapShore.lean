import LinearMatroid.SwapLink

namespace LinearMatroid.SwapShore
open SwapComponents
variable {α : Type} {M : Rank α} {p q : α → α → Prop}
    {x y : α} {H B : Mask α}

theorem flip (e : edge M p x y) : edge M p y x := by
  obtain ⟨ne,S,i,a,b,d⟩ := e
  have eq : add x (add y S) = add y (add x S) := by
    funext z
    simp [add, or_left_comm]
  rw [eq, Nat.add_comm (M.r (add x S))] at d
  exact ⟨Ne.symm ne,S,i,b,a,d⟩

theorem shrink (ext : ∀ x y, p x y → q x y) (e : edge M q x y) :
    edge M p x y := by
  obtain ⟨ne,S,i,a,b,d⟩ := e
  exact ⟨ne,S,fun u v h => i u v (ext u v h),
    ⟨a.1, fun t h => a.2 t (ext t x h)⟩,
    ⟨b.1, fun t h => b.2 t (ext t y h)⟩,d⟩

theorem independent (chain : ∀ u v, H u → H v → u ≠ v → q u v ∨ q v u)
    (hx : H x) (e : edge M q x y) : ¬ H y := by
  obtain ⟨ne,S,_,a,b,_⟩ := e
  intro hy
  exact (chain x y hx hy ne).elim (fun h => a.1 (b.2 x h)) (fun h => b.1 (a.2 y h))

/-- Attach only separator vertices with an actual surviving edge. -/
def shore (M : Rank α) (q : α → α → Prop) (H B : Mask α) : Mask α :=
  fun x => (¬ H x ∧ B x) ∨ (H x ∧ ∃ y, edge M q x y ∧ B y)

theorem separated (ext : ∀ u v, p u v → q u v)
    (tr : ∀ a b c, q a b → q b c → q a c) (irr : ∀ a, ¬ q a a)
    (xs : List α) (ord : order q xs) (full : ∀ a, a ∈ xs)
    (ind : ∀ u v, H u → edge M q u v → ¬ H v)
    (piece : ∀ u v, ¬ H u → ¬ H v → edge M p u v → (B u ↔ B v)) :
    closed M q (shore M q H B) := by
  classical
  suffices step : ∀ u v, edge M q u v → shore M q H B u → shore M q H B v from
    fun u v e => ⟨step u v e,step v u (flip e)⟩
  intro u v e a
  rcases a with ⟨hu,bu⟩ | ⟨hu,w,f,bw⟩
  · by_cases hv : H v
    · exact .inr ⟨hv,u,flip e,bu⟩
    · exact .inl ⟨hv,(piece u v hu hv (shrink ext e)).mp bu⟩
  · have link : SwapLink.linked M q u B :=
      fun a b ea eb ab => piece a b (ind u a hu ea) (ind u b hu eb) (shrink ext ab)
    exact .inl ⟨ind u v hu e,(SwapLink.connected tr link irr xs ord full f e).mp bw⟩

/-- Two distinct pieces cannot both acquire a separator vertex. -/
theorem disjoint {D : Mask α}
    (apart : ∀ a, ¬ H a → B a → ¬ D a)
    (ind : ∀ u v, H u → edge M q u v → ¬ H v)
    (cl : closed M q (shore M q H B))
    (b : shore M q H B x) (d : shore M q H D x) : False := by
  rcases d with ⟨hx,dx⟩ | ⟨hx,y,e,dy⟩
  · exact apart x hx ((b.resolve_right (fun h => hx h.1)).2) dx
  · have ny := ind x y hx e
    have by' := (cl x y e).mp b
    exact apart y ny ((by'.resolve_right (fun h => ny h.1)).2) dy

/-- Rank conservation bounds the ambiguous part of a sorted separator.
The two complementary counts are wins in the unsorted core. -/
theorem cap (early late a b d : Nat) (rank : early+a = late+b)
    (core : a ≤ d) : d + (late - early) ≤ 2*d := by omega

theorem turnShrink {z : α} (ext : ∀ a b, p a b → q a b)
    (t : SwapLink.turn M q x y z) : SwapLink.turn M p x y z := by
  obtain ⟨A,i,a,b,c,rest⟩ := t
  have av : ∀ u, avail q A u → avail p A u :=
    fun u h => ⟨h.1,fun v e => h.2 v (ext v u e)⟩
  exact ⟨A,fun u v h => i u v (ext u v h),av _ a,av _ b,av _ c,rest⟩

/-- Colour edges by membership in any one cluster of surviving turns.
The cluster's incident vertices are closed under possible exchanges. -/
theorem cluster (ext : ∀ a b, p a b → q a b)
    (tr : ∀ a b c, q a b → q b c → q a c) (irr : ∀ a, ¬ q a a)
    (xs : List α) (ord : order q xs) (full : ∀ a, a ∈ xs)
    (mark : α → α → Prop) (sym : ∀ a b, mark a b → mark b a)
    (live : α → α → Prop) (keep : ∀ a b, edge M q a b → live a b)
    (same : ∀ a b c, SwapLink.turn M p a b c →
      live a b → live a c → live b c → (mark a b ↔ mark a c)) :
    closed M q (fun a => ∃ b, edge M q a b ∧ mark a b) := by
  have step (a b : α) (e : edge M q a b) (h : ∃ c, edge M q a c ∧ mark a c) :
      ∃ c, edge M q b c ∧ mark b c := by
    obtain ⟨c,f,m⟩ := h
    have l : SwapLink.localLink M q a (mark a) := by
      intro u v t
      obtain ⟨au,av,uv⟩ := SwapLink.edges t
      exact same a u v (turnShrink ext t) (keep a u au) (keep a v av) (keep u v uv)
    exact ⟨a,flip e,sym a b ((SwapLink.localConnected tr l irr xs ord full f e).mp m)⟩
  exact fun a b e => ⟨step a b e,step b a (flip e)⟩

/-- A balanced split survives the reattachment of even the whole shore. -/
theorem balance (n core sep child : Nat)
    (balanced : 3*core ≤ 2*n) (small : 12*sep ≤ n)
    (attached : child ≤ core + sep) : 4*child ≤ 3*n := by omega

/-- Even three consecutive worst children leave the current dyadic scale. -/
theorem scale (a b c d : Nat)
    (ab : 4*b ≤ 3*a) (bc : 4*c ≤ 3*b) (cd : 4*d ≤ 3*c) :
    2*d ≤ a := by omega

end LinearMatroid.SwapShore
