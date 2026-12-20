/-
`(*watcher).Watch(ctx, key, opts...)` by a client of auth-on members at other machines, at the cluster view,
with the auth row: proved (#98, 2026-12-19; until then an interim trust-boundary axiom, `notes/etcd-dist-watchon.md`,
reviewed in `notes/axiom-review/watchon-dist.md`). Lean-first (no Rocq counterpart).

`WatchOn_dist.wp_proof` is `watcher.Watch.spec` at `tbl = true` (`Spec/go_etcd_io/etcd/client/v3/watcher__Watch.lean`)
over the auth-on table client, as `Watch_dist.wp_proof` (`WatchDist.lean`) over the auth-off one:
* the client's `Watcher` is a client watcher at the auth-on table environment, its connection's attempts carrying
  the principal's tokens (`watchUserAt_watcherRT`), the `Watch` stream registered at every endpoint from the
  floors' own address facts (`tblMembers_on`: the table's server fact carries the serving member's floor);
* the creates carry the floor `m` (`□ V.T.up m`, `tblOn`'s), and the row law (`rowLawW_on`) gives a created
  response's check as `watchCheckedD` (`authon.watchCheckV_D`, at the serving member's floor, with the token's binding
  through `New`'s `attemptTokOk` and the caller's `outTokOkS`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchOnDist
public import Spec.go_etcd_io.etcd.client.v3.watcher__Watch
public import Spec.context.ErrAny
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchOnTable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Iris.ProofMode Net client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`WatchOn_dist`** (see the spec and the file header): `watcher.Watch.spec` at `tbl = true` over the auth-on
table client's watcher, at the floor `m`, the row `watchCheckedD`. -/
theorem WatchOn_dist.wp_proof
    (wp_Watch : watcher.Watch.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG)) :
    WatchOn_dist.spec (GF := GF) (hG := hG) := by
  intro π cl w eps t V0 Γ cfg γR L₀ m ctx cs om key sl opts rev Q _hau hauth _hγR ho
  iintro %Φ ⟨#P1, #P2, #P3, #Hwu, #Ht, %Hne, #Hfl, #Hctx, #Hom, #Hopts, %Hreq, #Hau⟩ HΦ
  have hA : WEnv.addrs (GF := GF) { tableWEnv Γ eps t V0 with T := tblOn Γ γR L₀ m } = eps :=
    tableWEnv_addrs Γ eps t V0
  ihave #HM := tblMembers_on { tableWEnv Γ eps t V0 with T := tblOn Γ γR L₀ m } Γ γR L₀ m eps rfl hauth $$ Hfl
  ihave ⟨%conn, %wc, %lg, %ics, #HwR, #Hk⟩ := watchUserAt_watcherRT wp_ErrAny cl w eps
    { tableWEnv Γ eps t V0 with T := tblOn Γ γR L₀ m } Γ cfg rfl rfl hA (by simp [tableWEnv]) Hne
    $$ [P1 P2 P3 Hwu Ht HM]
  · unfold callerSupplied
    rw [show (({ tableWEnv Γ eps t V0 with T := tblOn Γ γR L₀ m } : WEnv GF).mem 0).2.tag = t from rfl]
    iframe #
  ihave #Hlaw := rowLawW_on
    { ({ tableWEnv Γ eps t V0 with T := tblOn Γ γR L₀ m } : WEnv GF) with
      conn := conn, ics := ics, wc := wc, lg := lg }
    Γ eps γR (principalOf cfg) L₀ om m rfl hA ho $$ Hk
  have wp_WatchT := wp_Watch true w
    { ({ tableWEnv Γ eps t V0 with T := tblOn Γ γR L₀ m } : WEnv GF) with
      conn := conn, ics := ics, wc := wc, lg := lg } Γ.kv
    ctx cs om key sl opts rev Q m
  simp only [↓reduceIte] at wp_WatchT
  iapply (wp_WatchT (fun k e => watchCheckedD eps Γ γR (principalOf cfg) L₀ k e)) $$ []
  · iframe #
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact Hreq
    isplitr
    · ipureintro; rfl
    iintro !>
    simp only [tblOn]
    ipureintro; trivial
  inext
  iintro %ch %γw Hpost
  have hk : (tableWEnv (GF := GF) Γ eps t V0).kv = Γ.kv := rfl
  isimp only [hk] at Hpost
  iapply HΦ
  iexact Hpost

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
