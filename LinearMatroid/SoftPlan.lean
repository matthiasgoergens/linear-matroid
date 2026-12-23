import LinearMatroid.SoftBlock
import LinearMatroid.SoftMark
import LinearMatroid.TwoSamplePlan
import LinearMatroid.TwoSampleRank

/-! Sampling without a sorted-arrivals hypothesis. Each fresh bag has
its own one-ended soft heap. A second scan, paid for after the sample
answer is known, makes the certificates observable. -/
namespace LinearMatroid.SoftOrder
open Offline hiding size rank
open Two Two.Sample

def Oracle (C : Nat) :=
  ∀ (xs : IDs) (K : Worlds), xs.Nodup → (∀ w, K w → injective w) →
    Can K (fun J => ∃ reports, ∀ w, J w → Drain xs reports w (xs.length/64)) (C*xs.length)

private def Ready (s : Tree) (K : Worlds) :=
  ∃ (t : Tree) (pick : Weight → Test → IDs),
  (∀ w, K w → Plan (fun z => z = w) s t (pick w) (cost s + (ids s).length/64) (cost s)) ∧
  ∀ a : Test, ∀ J : Worlds, (∀ w, J w → K w) →
    Can J (fun L => ∃ zs, ∀ w, L w → pick w a = zs) (2*(ids s).length)

private theorem relax {K : Worlds} {s t : Tree} {p : Test → IDs} {g h i : Nat}
    (P : Plan K s t p g i) (le : g ≤ h) : Plan K s t p h i :=
  ⟨P.sub,by have := P.high; omega,P.covers,P.upper,P.pops,P.part,
    fun a => by have := P.count a; omega,P.scale,P.link⟩

private theorem atom {xs reps : IDs} {w : Weight}
    (g : Good xs reps w (xs.length/64)) :
    Plan (fun z => z = w) (fresh xs) (fresh reps) (marks xs reps w)
      (1+xs.length/64) 0 := by
  constructor
  · exact g.sub
  · simp only [fresh,ids,List.nil_append]; have := g.high; omega
  · simpa [size,eval_fresh] using g.low
  · simpa [size,eval_fresh] using g.sub.length_le
  · simp [rank,eval_fresh]
  · intro a; exact List.filter_sublist
  · intro a
    simp only [fresh,ids,List.nil_append]
    have := many g.upper a
    omega
  · rintro _ rfl i
    simpa [eval_fresh] using g.scale i
  · rintro _ rfl inj a x hx
    obtain ⟨ix,e⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,le⟩ := List.any_eq_true.mp e
    obtain ⟨iy,ay⟩ := List.mem_filter.mp hy
    refine ⟨y,iy,ay,of_decide_eq_true le,?_,fun _ => .inr (fresh_live ix)⟩
    simp [View.rej,view,eval_fresh]

private theorem append_scan {P Q : Weight → IDs} {J : Worlds} {n m : Nat}
    (x : Can J (fun L => ∃ r, ∀ w, L w → P w = r) n)
    (y : ∀ I : Worlds, (∀ w, I w → J w) → Can I (fun L => ∃ r, ∀ w, L w → Q w = r) m) :
    Can J (fun L => ∃ zs, ∀ w, L w → P w ++ Q w = zs) (n+m) := by
  apply x.bind
  rintro I sub ⟨r,h⟩
  apply (y I sub).bind (m:=0)
  rintro L sl ⟨q,g⟩
  exact .leaf ⟨r++q,fun w hw => by rw [h w (sl _ hw),g w hw]⟩

private theorem prepare {C : Nat} (oracle : Oracle C) (s : Tree) (nd : (ids s).Nodup)
    (K : Worlds) (safe : ∀ w, K w → injective w) :
    Can K (Ready s) ((C+4)*(ids s).length) := by
  induction s generalizing K with
  | nil =>
    refine .leaf ⟨.nil,fun _ _ => [],?_,fun _ _ _ => .leaf ⟨[],fun _ _ => rfl⟩⟩
    intro w _
    constructor <;> simp [ids,eval,size,rank,cost,span]
  | join s u is iu =>
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    rw [ids,List.length_append,Nat.mul_add]
    apply (is l K safe).bind
    rintro J sub ⟨t,p,h,x⟩
    apply (iu r J (fun w hw => safe w (sub w hw))).bind (m:=0)
    rintro L sl ⟨v,q,g,y⟩
    refine .leaf ⟨.join t v,fun w a => p w a ++ q w a,?_,?_⟩
    · intro w hw
      exact relax ((h w (sl _ hw)).join (g w hw) nd)
        (by simp only [cost,ids,List.length_append]; omega)
    · intro a I si
      rw [ids,List.length_append,Nat.mul_add]
      exact append_scan (P:=fun w => p w a) (Q:=fun w => q w a)
        (x a I (fun w hw => sl _ (si _ hw))) (fun M sm => y a M (fun w hw => si _ (sm w hw)))
  | batch s xs k j ih =>
    obtain ⟨l,r,_⟩ := List.nodup_append.mp nd
    rw [ids,List.length_append,Nat.mul_add,Nat.add_mul C 4 xs.length]
    apply (ih l K safe).bind
    rintro J sub ⟨t,p,h,x⟩
    apply (oracle xs J r (fun w hw => safe w (sub w hw))).bind
    rintro L sl ⟨reports,d⟩
    apply (group r (fun w hw => safe w (sub _ (sl _ hw)))
      (ys:=reports.flatten) (fun w hw => (d w hw).covers r)).bind (m:=0)
    rintro I si ⟨reps,g⟩
    let kk := min k (size s + xs.length)
    refine .leaf ⟨trimmed (.join s (fresh xs)) (.join t (fresh reps)) kk j,
      fun w a => p w a ++ marks xs reps w a,?_,?_⟩
    · intro w hw
      have Q := (h w (sl _ (si _ hw))).join (atom (g w hw)) nd
      have ok : kk ≤ size (.join s (fresh xs)) := by
        simp only [size,eval,plus,eval_fresh]; exact Nat.min_le_right _ _
      have R := (Q.trim_fixed kk j ok).cast (s':=.batch s xs k j)
        (by simp [ids,fresh]) (normalize s xs k j)
      exact relax R (by simp only [ids,cost,List.length_append]; omega)
    · intro a M sm
      by_cases ex : ∃ v, M v
      · obtain ⟨v,hv⟩ := ex
        rw [ids,List.length_append,Nat.mul_add]
        exact append_scan (P:=fun w => p w a) (Q:=fun w => marks xs reps w a)
          (x a M (fun w hw => sl _ (si _ (sm _ hw))))
          (fun T _ => scan xs reps a T (g v (sm v hv)).sub)
      · exact .leaf ⟨[],fun w hw => (ex ⟨w,hw⟩).elim⟩

end LinearMatroid.SoftOrder

namespace LinearMatroid.SoftOrder
open Offline hiding size rank
open Two

def Prepared (s : Tree) (J : Worlds) :=
  (¬ ∃ w, J w) ∨ ∃ t : Tree, size t = 0 ∧ (ids t).Nodup ∧ (ids t).length < (ids s).length ∧
    ∀ L : Worlds, (∀ w, L w → J w) → Exact t L →
    Can L (fun H => (¬ ∃ w, H w) ∨ ∃ m : Test,
      (∀ v, H v → ∀ x ∈ ids s, m x = true → hit v s x) ∧
      8*((ids t).length+((ids s).filter (fun x => !(m x))).length) ≤ 7*(ids s).length)
      (2*(ids s).length)

/-- The charge for the second scan is deferred until the sample has been
solved. The input batches need not be sorted or bounded in size. -/
theorem pass {C : Nat} (oracle : Oracle C) (s : Tree) (nd : (ids s).Nodup)
    (empty : size s = 0) (big : (ids s).length ≤ 2*rank s)
    (pos : 0 < (ids s).length) (few : 108*cost s ≤ (ids s).length)
    (K : Worlds) (safe : ∀ w, K w → injective w) :
    Can K (Prepared s) ((C+4)*(ids s).length) := by
  apply (prepare oracle s nd K safe).bind (m:=0)
  rintro J sj ⟨t,pick,plan,scanAfter⟩
  apply Can.leaf
  by_cases ex : ∃ w, J w
  · obtain ⟨w,hw⟩ := ex
    have P := plan w hw
    have upper := P.upper
    have small := P.high
    have nt := P.sub.nodup nd
    refine .inr ⟨t,by omega,nt,by omega,?_⟩
    rintro L sl ⟨a,ans⟩
    apply (scanAfter a L sl).bind (m:=0)
    rintro H sh ⟨zs,hz⟩
    apply Can.leaf
    by_cases eh : ∃ v, H v
    · obtain ⟨v,hv⟩ := eh
      let m : Test := fun x => decide (x ∈ zs)
      refine .inr ⟨m,?_,?_⟩
      · intro u hu x _ hx
        have F := plan u (sl u (sh _ hu))
        have inj := safe u (sj u (sl _ (sh _ hu)))
        have m' : x ∈ pick u a := by rw [hz u hu]; exact of_decide_eq_true hx
        obtain ⟨y,hy,ay,_,guard⟩ := F.link u rfl inj a x m'
        exact guard.rejected ((ans u (sh u hu) y hy).mp ay)
      · have F := plan v (sl v (sh _ hv))
        have c := F.count a
        have z := F.part a
        rw [hz v hv] at c z
        rw [rank_count nt (safe v (sj v (sl _ (sh _ hv)))) (ans v (sh v hv))] at c
        have p := F.pops
        have pay := Forest.pay zs (ids s) (z.nodup nd) z.subset
        unfold m
        omega
    · exact .inl eh
  · exact .inl ex

end LinearMatroid.SoftOrder
