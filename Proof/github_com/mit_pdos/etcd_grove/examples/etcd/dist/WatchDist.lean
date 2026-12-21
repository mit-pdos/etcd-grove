/-
`(*watcher).Watch(ctx, key, opts...)` and `(*watcher).RequestProgress(ctx)` by a client of members at other
machines, at the cluster view (`notes/etcd-dist-plan.md` §22): theorems since #92 watchdist S3 (2026-12-10), from
the single-process proofs. Until then two interim trust-boundary axioms (route (b) of §22.6); their history, the
`∀ V` form's encapsulation argument and its triggers, is in `git log` of this file. Lean-first (no Rocq
counterpart).

**The route** (§22.6 route (a), `/shared/tmp/etcd-grove-d4/watchdist/PLAN.md`): the view's `Watch` entry (`etcdSvc Γ mid`'s
`/etcdserverpb.Watch/Watch`, `etcdWatchSvc Γ.kv mid` with auth off, `authon.etcdWatchSvcOn Γ mid` with auth on)
binds each response to some member's watch server and facts meeting the client's laws at `Γ.kv`
(`watchSrvAtV_lawsAt`). The client's proof reads each response's facts one way, through `WEnv.tbl`
(`watchConnFacts`' `watchSpecW`, #92 S1), so a client of the service table is a client watcher at the table's
environment (`tableWEnv Γ eps t V0`, `WatchClientDist.lean`; `watchClientAt_watcherR`, `WatchTable.lean`): its
members the endpoints, its stand-in member's auth tag `t` at mode `off` (so the auth row holds of any caller), its
KV `Γ.kv`. Such a watcher has no firing capability (no member's KV core to fire a read update at the call), so it
is `isClientWatcherR`, and `Watch` is `watcher.Watch.spec` at `tbl = true` (the element `watchStateElemPD`, no row).

**The statements** (R1, approved by coordinator-E, 2026-12-10): stated at `tableWEnv Γ eps t V0` instead of every
`V` (they claim less: the callers pick the environment), with the stand-in tag `auth.modeTag t .off` and `eps ≠ []`
(`New`'s, `plainEndpoints`) in the precondition.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchDist
public import Spec.go_etcd_io.etcd.client.v3.watcher__Watch
public import Spec.go_etcd_io.etcd.client.v3.watcher__RequestProgress
public import Spec.context.ErrAny
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchTable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`(*watcher).Watch(ctx, key, opts...)` across machines** (see the spec and the file header):
`watcher.Watch.spec` at `tbl = true` (no `fireCap`; the caller's bound `0`) over the table client's watcher
(`watchClientAt_watcherR`). -/
theorem Watch_dist.wp_proof
    (wp_Watch : watcher.Watch.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG)) :
    Watch_dist.spec (GF := GF) (hG := hG) := by
  intro π cl w eps t V0 Γ ctx cs om key sl opts rev Q
  iintro %Φ ⟨#P1, #P2, #P3, #Hwc, #Ht, %Hne, #Hctx, #Hom, #Hopts, %Hreq, #Hau⟩ HΦ
  ihave ⟨%conn, %wc, %lg, %ics, #HwR⟩ := watchClientAt_watcherR wp_ErrAny cl w eps t V0 Γ Hne
    $$ [P1 P2 P3 Hwc Ht]
  · unfold callerSupplied; iframe #
  have wp_WatchT := wp_Watch true w { tableWEnv Γ eps t V0 with conn := conn, ics := ics, wc := wc, lg := lg } Γ.kv
    ctx cs om key sl opts rev Q 0
  simp only [↓reduceIte] at wp_WatchT
  have hk : (tableWEnv (GF := GF) Γ eps t V0).kv = Γ.kv := rfl
  -- (#98 WatchOn W3) no row: `Rw := True`, the bound `0` (`tblZero`'s), a law that holds outright
  iapply (wp_WatchT (fun _ _ => iprop(True))) $$ []
  · iframe #
    isplitr
    · ipureintro
      rfl
    isplitr
    · ipureintro
      exact Hreq
    isplitr
    · ipureintro
      rfl
    isplitr
    · iintro !>
      simp only [tableWEnv, tblZero]
      itrivial
    unfold rowLawW
    iintro !> %m %md %a %R %k %e %_ - - -
    imodintro
    iintro !>
    itrivial
  inext
  iintro %ch %γw Hpost
  isimp only [hk] at Hpost
  iapply HΦ
  iexact Hpost

/-- **`(*watcher).RequestProgress(ctx)` across machines** (see the spec and the file header):
`watcher.RequestProgress.spec` over the table client's watcher (`watchClientAt_watcherR`). -/
theorem RequestProgress_dist.wp_proof
    (wp_RP : watcher.RequestProgress.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG)) :
    RequestProgress_dist.spec (GF := GF) (hG := hG) := by
  intro π cl w eps t V0 Γ ctx cs
  iintro %Φ ⟨#P1, #P2, #P3, #Hwc, #Ht, %Hne, #Hctx, #HctxO⟩ HΦ
  ihave ⟨%conn, %wc, %lg, %ics, #HwR⟩ := watchClientAt_watcherR wp_ErrAny cl w eps t V0 Γ Hne
    $$ [P1 P2 P3 Hwc Ht]
  · unfold callerSupplied; iframe #
  iapply (wp_RP { tableWEnv Γ eps t V0 with conn := conn, ics := ics, wc := wc, lg := lg } w ctx cs) $$ [] HΦ
  iframe #

end proof

end etcd_dist
end EtcdGrove
end Perennial
