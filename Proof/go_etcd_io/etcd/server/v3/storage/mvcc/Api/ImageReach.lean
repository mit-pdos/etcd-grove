/-
**An image's history is a state the store reaches** (M6b-6 prep, 2026-12-10). Lean-first (no Rocq
counterpart).

`mvccImage D L c u` holds the image's facts `snap.imageOk`: `L` of a reachable state's shape (the
start's two empty revisions, then non-empty ones), well formed (`LogWf'`), and its compaction revision
`c` the records' (`-1`, or a revision of `L` past `0`). With every put of `L` short (`LogPutsLe
etcdKeyMax`, what the image does not record: a compacted put is gone from `D`), the state `⟨L, c,
none⟩` is reachable (`MvccReachable`): the commits of `L`'s revisions in order, then one compaction to
`c` (`mvccImage_reach`). What lets a receiver derive the certificate's `imageStOk` from the image and
the KV invariant (`etcdserver/robust/SnapImageSt.lean`, which takes this as a law: this module is
mvcc's internals; a linking module passes `mvccImage_reach`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.EtcdBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc
namespace api

open Iris Iris.BI Iris.ProofMode

section pure
variable [GooseExts]

/-- **The image's compaction revision**: never compacted (`-1`), or a revision of `L` past `0` (the
records' `recsOk`, `recsPos`). -/
theorem imageOk_crev {D : backend.Data} {L : Log} {c : Int} {u : Bool} (h : snap.imageOk D L c u) :
    c = -1 ∨ (1 ≤ c ∧ c < L.length) := by
  obtain ⟨rc, ents, -, -, -, ⟨hf, hs⟩, ⟨pf, ps⟩, -, hrc, -⟩ := h
  subst hrc
  unfold CmpRecs.crev
  split
  · rename_i hr
    unfold CmpRecs.resumes at hr
    have hr' := of_decide_eq_true hr
    unfold CmpRecs.schedRev at hr' ⊢
    cases hx : rc.sched with
    | none => simp [hx] at hr'
    | some x =>
      right
      simp only [Option.map_some, Option.getD_some]
      have := hs x hx; have := ps x hx; omega
  · unfold CmpRecs.finRev
    cases hx : rc.fin with
    | none => left; simp
    | some x =>
      right
      simp only [Option.map_some, Option.getD_some]
      have := hf x hx; have := pf x hx; omega

/-- **The start's revisions then non-empty well-formed short ones are reached** (nothing compacted,
nothing pending): each revision a commit's two steps (over the reversed tail, for the induction). -/
theorem reach_start_append_rev : ∀ (S : Log), (∀ cs ∈ S, cs ≠ []) →
    LogWf' ([[], []] ++ S.reverse) → LogPutsLe etcdKeyMax ([[], []] ++ S.reverse) →
    MvccReachable ⟨[[], []] ++ S.reverse, -1, none⟩
  | [], _, _, _ => MvccReachable.start
  | cs :: S, hne, hwf, hk => by
    have hne' : ∀ x ∈ S, x ≠ [] := fun x hx => hne x (List.mem_cons_of_mem _ hx)
    have hcs : cs ≠ [] := hne cs List.mem_cons_self
    rw [List.reverse_cons, ← List.append_assoc] at hwf hk
    have ih' := reach_start_append_rev S hne' (LogWf'.prefix hwf)
      (LogPutsLe.prefix (List.prefix_append _ _) hk)
    have hwf2 : LogWf ([[], []] ++ S.reverse ++ [cs]) := ⟨hwf.1 (by simp), hwf.2⟩
    have h := MvccReachable.commit _ (MvccReachable.notify _ cs ih' rfl hwf2 (hk cs (by simp)))
    have e : (MvccState.notify ⟨[[], []] ++ S.reverse, -1, none⟩ cs).commitPending =
        ⟨[[], []] ++ (cs :: S).reverse, -1, none⟩ := by
      simp [MvccState.notify, MvccState.commitPending, commitLog, hcs]
    rw [e] at h
    exact h

theorem reach_start_append (R : Log) (hne : ∀ cs ∈ R, cs ≠ [])
    (hwf : LogWf' ([[], []] ++ R)) (hk : LogPutsLe etcdKeyMax ([[], []] ++ R)) :
    MvccReachable ⟨[[], []] ++ R, -1, none⟩ := by
  have h := reach_start_append_rev R.reverse (fun cs hc => hne cs (List.mem_reverse.1 hc))
    (by rw [List.reverse_reverse]; exact hwf) (by rw [List.reverse_reverse]; exact hk)
  rwa [List.reverse_reverse] at h

/-- **An image's history, its puts short, is a reachable state** (pure). -/
theorem imageOk_reach {D : backend.Data} {L : Log} {c : Int} {u : Bool} (h : snap.imageOk D L c u)
    (hk : LogPutsLe etcdKeyMax L) : MvccReachable ⟨L, c, none⟩ := by
  have hc := imageOk_crev h
  obtain ⟨rc, ents, -, -, -, -, -, -, -, -, -, -, hwf, R, hL, hne⟩ := h
  subst hL
  have h0 := reach_start_append R hne hwf hk
  rcases hc with rfl | ⟨h1, h2⟩
  · exact h0
  · refine MvccReachable.compact _ c h0 rfl h1 (by show (-1 : Int) < c; omega) ?_
    simp only [MvccState.rev, List.length_append, List.length_cons, List.length_nil] at h2 ⊢
    omega

end pure

section vocabG
variable [GooseExts] [GooseInterp]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

/-- **An image's history, its puts short, is a reachable state** (`mvccImage`'s pure part,
`imageOk_reach`). -/
theorem mvccImage_reach (D : backend.Data) (L : Log) (c : Int) (u : Bool)
    (hk : LogPutsLe etcdKeyMax L) :
    mvccImage (GF := GF) D L c u ⊢ ⌜MvccReachable ⟨L, c, none⟩⌝ := by
  unfold mvccImage
  iintro ⟨-, %h⟩
  ipureintro
  exact imageOk_reach h hk

/-- (B8 step 2, 2026-12-11) **An image's facts**: `mvccImage`'s pure part, `snap.imageOk` (the crash skeleton's
`kvImgIn` reads a backend's KV state off it). -/
theorem mvccImage_ok (D : backend.Data) (L : Log) (c : Int) (u : Bool) :
    mvccImage (GF := GF) D L c u ⊢ ⌜snap.imageOk D L c u⌝ := by
  unfold mvccImage
  iintro ⟨-, %h⟩
  ipureintro
  exact h

end vocabG

end api
end mvcc
end EtcdGrove
end Perennial
