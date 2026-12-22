/- Lean-first (no Rocq counterpart).

# `healthRevUpd` from the kv and the cache workloads' stores (#102 item 9; `HealthRev.lean`) -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.HealthRev
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PendH
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsShares

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove.etcd_txnlin
open Classical

section global
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The kv workload's store** (`kvSysNs`, in the pending library's invariant): its revision counter. -/
theorem healthRevUpd_of_pendCtx (G : InM → Prop) (γk : KVNames) (γr : GName) (vw : KVState → GSt)
    (F : lintest.LinFam GF (linkv.PSet GSt InM)) (γ : PendNames) :
    pendCtx (Gg := Gg) (kvRG (GF := GF) G (kvSysNs (Gg := Gg) γk γr vw) kvEop) F γ ⊢ healthRevUpd γk := by
  iintro #Hinv
  iapply (healthRevUpd_of_acc γk
    (fun σ => iprop(monoNatAuthOwn γr 1 σ.rev ∗ True)) (fun σ => monoNatLbOwn γr σ.rev) (fun σ => ?_) (fun σ σ' => ?_))
  · iintro ⟨Ha, -⟩
    iapply monoNatLbOwn_get γr 1 σ.rev $$ Ha
  · iintro ⟨#Hl, Ha, -⟩
    ihave %h := monoNatLbOwn_valid γr 1 σ'.rev σ.rev $$ Ha Hl
    ipureintro; exact h.2
  have Hm := pendCtxN_kvMask
  iunfold kvHalfAcc
  iintro !>
  iunfold pendCtx at Hinv
  iinv Hinv with >Hb Hclose
  iunfold pendBody at Hb
  icases Hb with ⟨%h, %s, %st, %M, %nx, Hv, Hs, Hmap, %Hok⟩
  isimp only [kvRG] at Hs
  icases Hs with ⟨Hsys, %Hg⟩
  iunfold kvSysNs at Hsys
  icases Hsys with ⟨%σ, Hσ, Hrv, %Hns⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists σ
  iframe Hσ Hrv
  isplitl []
  · itrivial
  iintro ⟨Hσ, Hrv, -⟩
  imod Hmask with -
  imod Hclose $$ [Hv Hσ Hrv Hmap] with -
  · inext
    unfold pendBody
    iexists h, s, st, M, nx
    iframe Hv Hmap
    isplitl [Hσ Hrv]
    · simp only [kvRG]
      isplitl [Hσ Hrv]
      · iunfold kvSysNs
        iexists σ
        iframe Hσ Hrv
        ipureintro; exact Hns
      · ipureintro; exact Hg
    ipureintro; exact Hok
  imodintro
  itrivial

/-- The kv workload's orchestrator holds that invariant. -/
theorem healthRevUpd_of_kvOrch [π : NetProtoGS] [ρ : RemoteGS] (γk : KVNames) (γr : GName) (ns : List GoString)
    (ops : w64) : kvOrchPreS (Gg := Gg) (kvSysNs (Gg := Gg) γk γr gstOfNs) ns ops ⊢ healthRevUpd γk := by
  iintro H
  iunfold kvOrchPreS at H
  icases H with ⟨%γ, -, -, -, #Hp, -⟩
  iapply (healthRevUpd_of_pendCtx kvAll γk γr gstOfNs _ γ)
  iexact Hp

/-- **The cache workload's store** (`pendCtxH`), at the boot's compaction revision, with the history of its changes. -/
theorem healthRevUpd_of_pendCtxH (γkm : client.KMNames) (γ : PendHNames) :
    pendCtxH (Gg := Gg) γkm γ ⊢ healthRevUpd γkm.kv := by
  iintro #Hinv
  iapply (healthRevUpd_of_acc γkm.kv (fun σ => iprop(monoListAuthOwn γkm.ch 1 σ.changes ∗ ⌜BootForm σ⌝))
    (fun σ => iprop(monoListLbOwn γkm.ch σ.changes ∗ ⌜BootForm σ⌝)) (fun σ => ?_) (fun σ σ' => ?_))
  · iintro ⟨Hh, %hσ⟩
    ihave #Hl := monoListLbOwn_get γkm.ch 1 σ.changes $$ Hh
    iframe Hl
    ipureintro; exact hσ
  · iintro ⟨⟨#Hl, %h⟩, Hh, %h'⟩
    ihave %hp := mono_list_auth_lb_valid (GF := GF) γkm.ch 1 σ'.changes σ.changes $$ Hh Hl
    ipureintro
    rw [h.rev, h'.rev]
    exact hp.2.length_le
  iunfold kvHalfAcc
  iintro !>
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_kv)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hclose2
  iexists c.σ
  iframe Hσ Hch
  isplitl []
  · ipureintro; exact Hok.2.2.2.2.1
  iintro ⟨Hσ, Hch, -⟩
  imod Hclose2 with -
  imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
  · iapply bodyH_close γkm γ c.h c.s c.σ c.M c.nx c.rs Hok c.σ.changes c.σ.rev rfl rfl
    iframe Hv Hσ Hch Hm Hrs Hp Hl
  imodintro
  itrivial

end global

end etcd_dist_client
end EtcdGrove
end Perennial
