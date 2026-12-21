/- Lean-first (no Rocq counterpart).

# The kv instance's start under the namespace (etcd-grove#100, 2026-12-19)

`kvSysNs_boot`: the cluster's KV at the boot state is the
namespaced store's initial state (no key: `NsKeys` holds, and its view under `ns/` is the model's start), before
its revision counter (`kvSysNs0`); `kvSysNs_upInit` allocates the counter (#101 item 8).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.MembersStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsShares

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Iris.ProofMode Net
open EtcdGrove EtcdGrove.etcd_txnlin EtcdGrove.etcd_dist
open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open Classical

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [server_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem kvSysNs_boot (G : InM → Prop) (γk : KVNames) (hlog : γk.log0 = [[], []]) (ps : List w64)
    (bl : List EntryM) (hb : srvBootLogOk ps bl) :
    etcdKV (Gg := Gg) γk (kvModelSt γk (bootEntries bl)) ⊢
      (kvRG (GF := GF) G (kvSysNs0 (Gg := Gg) γk gstOfNs) kvEop).sysState
        (kvRG (GF := GF) G (kvSysNs0 (Gg := Gg) γk gstOfNs) kvEop).B.init := by
  have h : kvModel γk (bootEntries bl) = [[], []] := by
    rw [kvModel_bootE _ ps bl hb, hlog]
  have hkvs : (kvModelSt γk (bootEntries bl)).kvs = [] := by
    unfold kvModelSt
    rw [h, kvStateOf_kvs]
    rfl
  have hst : gstOf (kvModelSt γk (bootEntries bl)) = gSt0 := by
    unfold kvModelSt gstOf gSt0
    rw [h, kvStateOf_kvs, kvStateOf_rev]
    rfl
  have hv : ViewOf nsPfx (kvModelSt γk (bootEntries bl)) (kvModelSt γk (bootEntries bl)) := by
    refine ⟨?_, rfl, rfl⟩
    rw [hkvs]; rfl
  have hns : NsKeys (kvModelSt γk (bootEntries bl)) := by
    intro v hv'; rw [hkvs] at hv'; cases hv'
  have hst' : gstOfNs (kvModelSt γk (bootEntries bl)) = gSt0 := by
    unfold gstOfNs; rw [gstOf_viewOf hv, hst]
  show _ ⊢ iprop(kvSysNs0 (Gg := Gg) γk gstOfNs gSt0 ∗ ⌜kvGood gSt0⌝)
  iintro H
  isplitl [H]
  · unfold kvSysNs0
    iexists kvModelSt γk (bootEntries bl)
    iframe H
    ipureintro
    exact ⟨hns, hst', congrArg Prod.snd (kvFold_boot γk ps bl hb), fun v hv' => by rw [hkvs] at hv'; cases hv'⟩
  · ipureintro
    exact ⟨⟨List.Pairwise.nil, fun e he => by cases he⟩, fun e he => by cases he⟩

/-- **The store's initial state gets its revision counter** (`kvSysNs_up`, at the remote store's state). -/
theorem kvSysNs_upInit (G : InM → Prop) (γk : KVNames) :
    (kvRG (GF := GF) G (kvSysNs0 (Gg := Gg) γk gstOfNs) kvEop).sysState
        (kvRG (GF := GF) G (kvSysNs0 (Gg := Gg) γk gstOfNs) kvEop).B.init ⊢
      |==> ∃ γr, (kvRG (GF := GF) G (kvSysNs (Gg := Gg) γk γr gstOfNs) kvEop).sysState
        (kvRG (GF := GF) G (kvSysNs (Gg := Gg) γk γr gstOfNs) kvEop).B.init := by
  show iprop(kvSysNs0 (Gg := Gg) γk gstOfNs gSt0 ∗ ⌜kvGood gSt0⌝) ⊢
    iprop(|==> ∃ γr, kvSysNs (Gg := Gg) γk γr gstOfNs gSt0 ∗ ⌜kvGood gSt0⌝)
  iintro ⟨H, %Hg⟩
  imod (kvSysNs_up γk gstOfNs gSt0) $$ H with ⟨%γr, H⟩
  imodintro
  iexists γr
  iframe H
  ipureintro; exact Hg

end start

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
