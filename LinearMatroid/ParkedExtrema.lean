import LinearMatroid.SpanForecast

/-! Query-side price intervals. Only pending keys count toward activation. -/
namespace LinearMatroid.ParkedExtrema
variable {K : Type} {k : Nat} {w lo hi : K → Nat}

def Small (k : Nat) (S : K → Prop) :=
  ∀ xs : List K, xs.Nodup → (∀ x ∈ xs, S x) → xs.length < k

def Ready (k : Nat) (live : K → Prop) (hi : K → Nat) (x : K) :=
  live x ∧ ¬ Small k (fun y => live y ∧ hi y ≤ hi x)

theorem few (live : K → Prop) (hi : K → Nat) (pos : 0 < k) :
    Small k (fun x => live x ∧ ¬ Ready k live hi x) := by
  intro xs nd h
  cases xs with
  | nil => exact pos
  | cons x xs =>
    have pick (l : List K) (a : K) :
        ∃ b ∈ a :: l, ∀ y ∈ a :: l, hi y ≤ hi b := by
      induction l generalizing a with
      | nil => exact ⟨a,by simp,by simp⟩
      | cons c l ih =>
        obtain ⟨b,hb,e⟩ := ih c
        by_cases f : hi a ≤ hi b
        · exact ⟨b,List.mem_cons_of_mem _ hb,by grind⟩
        · exact ⟨a,by simp,by grind⟩
    obtain ⟨b,hb,e⟩ := pick xs x
    exact Classical.byContradiction fun big =>
      (h b hb).2 ⟨(h b hb).1,fun sm => big (sm _ nd fun y hy => ⟨(h y hy).1,e y hy⟩)⟩

theorem blockers (live : K → Prop) (pos : 0 < k) (a : Nat)
    (first : ∀ y, Ready k live hi y → a ≤ lo y) :
    Small k (fun y => live y ∧ lo y < a) := by
  intro xs nd h
  exact few live hi pos xs nd fun y hy =>
    ⟨(h y hy).1,fun r => Nat.not_lt_of_ge (first y r) (h y hy).2⟩

theorem bracket {live Q : K → Prop} {x : K} {a price : Nat}
    (ready : Ready k live hi x) (valid : ∀ y, live y → Q y ∧ w y < hi y)
    (low : ∃ y, Q y ∧ w y ≤ price)
    (high : Small k (fun y => Q y ∧ w y < price))
    (checked : ∀ y, Q y → a < w y) :
    a < price ∧ price < hi x := by
  obtain ⟨y,hy,hp⟩ := low
  refine ⟨Nat.lt_of_lt_of_le (checked y hy) hp, ?_⟩
  apply Nat.lt_of_not_ge
  intro bad
  apply ready.2
  intro xs nd h
  apply high xs nd
  intro z hz
  obtain ⟨liveZ,le⟩ := h z hz
  exact ⟨(valid z liveZ).1,Nat.lt_of_lt_of_le (valid z liveZ).2 (Nat.le_trans le bad)⟩

theorem penalty {x z t h : Nat} (miss : x < z) (vote : z < t) (old : t < h) :
    x < t ∧ ¬ t < z ∧ t < h := by omega

theorem last {a z t h h' : Nat} {prices : Nat → Prop}
    (greatest : ∀ p, prices p → p < h → p ≤ t)
    (miss : t ≤ z) (later : z ≤ a) (nested : h' ≤ h) :
    ¬ ∃ p, prices p ∧ a < p ∧ p < h' := by
  rintro ⟨p,hp,l,r⟩
  have := greatest p hp (by omega)
  omega

theorem budget {l r D p q k b W : Nat}
    (run : SpanForecast.Run (D+k*q) l r W)
    (mass : 4^b ≤ W) (unboosted : r ≤ b+p) :
    l+r+p ≤ 6*(D+k*q)+8*p+5 :=
  SpanForecast.budget run mass unboosted

end LinearMatroid.ParkedExtrema
