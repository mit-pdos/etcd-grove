/- The server samples the MVCC log and the compact revision in one read
update. They need not have the same Raft witness. The peer comparison
uses a common extension. Its read barrier must cover both observations. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashAgree
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.HashSample
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreApi

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic EtcdPb etcd_dist
open go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Retain the sample for agreement, and join the committed observations
to obtain one prefix for the checker. -/
theorem hashAnswerOk_of_sample (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (A : List EntryModel) (c : Int)
    (req : w64) (kh : KeyValueHash) (cur : w64) (hreq : 0 ≤ sint.Z req)
    (ha : mvcc.hashAnswerAt (kvModel γr.kv A) c req kh cur) :
    srvRLogLb (GF := GF) γr.raft A ∗ compactCommitted γr c ⊢
      hashAnswerOk γ γk kh.Revision' kh.CompactRevision' kh.Hash' ∗
      ∃ P, srvRLogLb γ P ∗ ⌜sint.Z cur < (kvModel γk P).length ∧
        sint.Z kh.CompactRevision' ≤ crevOf γk P⌝ := by
  obtain ⟨⟨hc, hcr, hr, hf, hx⟩, hh⟩ := ha.nonneg hreq
  iintro ⟨#HA, #Hc⟩
  iunfold compactCommitted at Hc
  icases Hc with ⟨%B, #HB, %hb⟩
  ihave #Hanswer := hashAnswerOk_of_prefixes γ γk γr hm A B _ _ _ ha.1 hc hcr hr
    (Int.le_trans hf hb) hx $$ [$HA $HB]
  iframe Hanswer
  obtain ⟨hg, hc0, hch, hlog⟩ := hm
  rw [kvModel_congr γk γr.kv hc0 hch hlog] at hh
  iapply hashAnswerOk_peer_bounds γ γk A cur _ _ _ hh
  iframe Hanswer
  rw [← hg]
  iExactEq HA; rfl

/-- The response fields used by Maintenance are the two revisions and the
digest computed by HashByRev. The header need not be the requested revision. -/
theorem hashKV_reply (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (q : HashKVReqC) (Φ : HashKVRespC → IProp GF)
    (kh : KeyValueHash) (cur : w64) (a : HashKVRespC)
    (hr : a.hashRevision = kh.Revision') (hc : a.compactRevision = kh.CompactRevision')
    (hx : a.hash = kh.Hash') :
    etcdHashKVSpecV (hashAnswerOk γ γk) q Φ ∗
      hashSamplePost (fun σ => iprop(srvApi.kvNx γr σ.log ∗ compactCommitted γr σ.crev))
        q.revision kh cur GoInterface.nil ⊢ Φ a := by
  iintro ⟨Hrpc, Hpost⟩
  iunfold etcdHashKVSpecV at Hrpc
  icases Hrpc with ⟨%hq, Hreply⟩
  iunfold hashSamplePost at Hpost
  icases Hpost with ⟨%σ, ⟨#Hnx, #Hc⟩, %hs⟩
  iunfold srvApi.kvNx at Hnx
  icases Hnx with ⟨%A, #HA, %hA⟩
  have ha := hs.2 rfl
  rw [← hA.1] at ha
  iapply Hreply $$ %a
  rw [hr, hc, hx]
  icases hashAnswerOk_of_sample γ γk γr hm A σ.crev _ kh cur hq.2 ha $$ [$HA $Hc]
    with ⟨#Hanswer, -⟩
  iexact Hanswer

variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

omit raftAsm in
/-- Check a previously published compaction lower bound at the very same
read update that returns the revision. The abort arm retains the update. -/
theorem hashRead_floor (γ : MvccName) (c : Int) (Q : MvccState → IProp GF) :
    compactFloor (GF := GF) γ c ∗ srvApi.auRead γ Q ⊢
      srvApi.auRead γ (fun σ => iprop(Q σ ∗ ⌜c ≤ σ.crev⌝)) := by
  iintro ⟨#Hfloor, Hau⟩
  unfold srvApi.auRead
  iauintro
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%σ, Hσ, Hcl⟩
  imodintro
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    icases Hcl with ⟨Hab, -⟩
    iapply Hab $$ Hσ
  · iintro Hσ
    icases compactFloor_sample γ σ c $$ [$Hfloor $Hσ] with ⟨Hσ, %hc⟩
    icases Hcl with ⟨-, Hco⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hco
    imod Hco $$ Hσ with HQ
    imodintro
    iframe HQ
    ipureintro; exact hc

end Perennial.EtcdGrove.CorruptionCheck

end
