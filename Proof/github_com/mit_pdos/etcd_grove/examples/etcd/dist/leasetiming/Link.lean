/-
`examples/etcd/dist/leasetiming`'s linked results, the orchestrator's side (lease-timing, etcd-grove#90): `Run`
over its callees' proofs (`RunPrefix`, `clampTTL`, `RunSized` with `Codec` over `enc`'s linked codec, `Attempt`,
`Gen` over `strconv.Itoa`, `Model`), perclient's `History`, lintest's `CounterClock` and porcupine's
`CheckOperationsVerbose`), `Tally` and `Counts.String`; remote's `Do.spec_svc` at the workload's `Input`/`Output`
(`wp_Do_svc`, `RunLeaseTiming.specSvc`'s `ltDo.law` is proved from it, `ltDo_law`). Hand-written, as `enc`'s and `kvremote`'s (`etc/gen-link.py`
has no mode for the dist workloads). The client machines' `Node` (`wp_Node`): `Node.wp_proofSvc` over the linked
`CacheOp`/`WriterOp` (`wp_CacheOp`, `wp_WriterOp`: the cache's methods over client/v3's linked specs and the lease
laws `grantPromise_law_holds`, `revoke_law_holds`, `keepAliveOnce_law_holds`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Run
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunPrefix
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RunSized
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.clampTTL
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Attempt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Gen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.uniform
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Model
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.partition
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.step
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.lookup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.setReg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.without
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.regEqual
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Tally
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Counts__String
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc.Link
public import Proof.strconv.Itoa
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Link
public import Proof.github_com.anishathalye.porcupine.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Link
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Do
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeSvc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Node
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheOp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.WriterOp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__get
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__put
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__renew
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__release
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache__entryOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ctx
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.own
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ownLost
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.rangeVal
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.guaranteed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.idle
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Rotate
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.GrantLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RevokeLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.KeepAliveLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantLiveDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseRevokeLiveDist
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.Compare
public import Proof.go_etcd_io.etcd.client.v3.CreateRevision
public import Proof.go_etcd_io.etcd.client.v3.WithLease
public import Proof.go_etcd_io.etcd.client.v3.LeaseValue
public import Proof.go_etcd_io.etcd.client.v3.mustInt64
public import Proof.go_etcd_io.etcd.client.v3.mustInt64orLeaseID
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseRange
public import Perennial.Proof.time.Link
public import Perennial.Proof.context.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground
public import Proof.time.ClockAtomicLinked
public import Proof.time.Time__After
public import Proof.time.AddMonoInterim
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Net
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open EtcdGrove.enc

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [NaInvG GF]

theorem wp_clampTTL : clampTTL.spec (GF := GF) (hG := hG) := clampTTL.wp_proof
theorem wp_Attempt : Attempt.spec (GF := GF) (hG := hG) := Attempt.wp_proof wp_clampTTL
theorem wp_Gen : Gen.spec (GF := GF) (hG := hG) :=
  Gen.wp_proof uniform.wp_proof wp_clampTTL EtcdGrove.strconv.Itoa.wp_proof
theorem wp_step : step.spec (GF := GF) (hG := hG) :=
  step.wp_proof lookup.wp_proof setReg.wp_proof without.wp_proof
theorem wp_Model : Model.spec (GF := GF) (hG := hG) :=
  Model.wp_proof partition.wp_proof wp_step regEqual.wp_proof
theorem wp_Tally : Tally.spec (GF := GF) (hG := hG) := Tally.wp_proof
theorem Counts.wp_String : Counts.String.spec (GF := GF) (hG := hG) :=
  Counts.String.wp_proof EtcdGrove.strconv.Itoa.wp_proof

end linked

section linkedNet
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [NaInvG GF]

theorem wp_Codec [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] :
    github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec.spec (GF := GF) (hG := hG) :=
  github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Codec.wp_proof Enc.wp_Int Enc.wp_Str
    Enc.wp_I64 Enc.wp_Bool wp_NewDec Dec.wp_Int Dec.wp_Str Dec.wp_I64 Dec.wp_Bool Dec.wp_Done

/-- **The orchestrator's `Run`, linked.** -/
theorem wp_Run [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [π : NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] :
    Run.spec (GF := GF) (hG := hG) :=
  Run.wp_proof (RunPrefix.wp_proof wp_clampTTL
    (RunSized.wp_proof wp_Codec wp_Attempt wp_Gen wp_Model EtcdGrove.perclient.wp_History
      EtcdGrove.lintest.wp_CounterClock EtcdGrove.porcupine.wp_CheckOperationsVerboseP))

/-- **remote's `Do` with a service's slot update**, at the workload's `Input`/`Output`, linked. -/
theorem wp_Do_svc [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [π : NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS] :
    github_com.mit_pdos.etcd_grove.examples.lib.remote.Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := Output) :=
  github_com.mit_pdos.etcd_grove.examples.lib.remote.Do.wp_proof_svc EtcdGrove.remote.wp_attempt
    EtcdGrove.remote.wp_hang github_com.goose_lang.primitive.wp_NewProph
    github_com.goose_lang.primitive.ProphId.wp_ResolveU64

end linkedNet

section linkedNode
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [NaInvG GF]
variable [π : NetProtoGS] [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]

/-- client/v3's `Compare`, linked (its callees: `Cmp.Clone`, `Cmp.ensureCompare`, `mustInt64`,
`mustInt64orLeaseID`). -/
theorem wp_Compare : _root_.Perennial.EtcdGrove.Compare.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.Compare.wp_proof _root_.Perennial.EtcdGrove.client.v3.Cmp.wp_Clone
    _root_.Perennial.EtcdGrove.client.v3.Cmp.wp_ensureCompare _root_.Perennial.EtcdGrove.mustInt64.wp_proof
    (_root_.Perennial.EtcdGrove.mustInt64orLeaseID.wp_proof _root_.Perennial.EtcdGrove.mustInt64.wp_proof)

theorem wp_ctx : _root_.Perennial.EtcdGrove.leasetiming.ctx.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.leasetiming.ctx.wp_proof _root_.Perennial.context.wp_Background
    _root_.Perennial.EtcdGrove.context.WithTimeoutBackground.wp_proof _root_.Perennial.EtcdGrove.context.wp_ErrAny

theorem wp_guaranteed : _root_.Perennial.EtcdGrove.leasetiming.guaranteed.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.leasetiming.guaranteed.wp_proof
    _root_.Perennial.EtcdGrove.time.Time.Add.interim_mono_wp_proof

theorem wp_idle : _root_.Perennial.EtcdGrove.leasetiming.idle.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.leasetiming.idle.wp_proof _root_.Perennial.time.wp_Sleep

/-- The cache machine's operation (`CacheOp`), linked: the cache's methods over the client's linked specs and the
three lease laws (`grantPromise_law_holds`, `revoke_law_holds`, `keepAliveOnce_law_holds`). -/
theorem wp_CacheOp (γ : LtNames) :
    _root_.Perennial.EtcdGrove.leasetiming.CacheOp.spec (GF := GF) (hG := hG) (fun _ => ltUpd γ ltEop)
      (ltNodeShare γ) :=
  _root_.Perennial.EtcdGrove.leasetiming.CacheOp.wp_proof γ
    (_root_.Perennial.EtcdGrove.leasetiming.cache.get.wp_proof
      _root_.Perennial.EtcdGrove.leasetiming.cache.entryOf.wp_proof wp_ctx
      _root_.Perennial.EtcdGrove.leasetiming.own.wp_proof
      (_root_.Perennial.EtcdGrove.leasetiming.rangeVal.wp_proof
        _root_.Perennial.EtcdGrove.ResponseOp.GetResponseRange.wp_proof)
      wp_guaranteed _root_.Perennial.EtcdGrove.client.v3.kv.wp_Txn _root_.Perennial.EtcdGrove.client.v3.txn.wp_If
      _root_.Perennial.EtcdGrove.client.v3.txn.wp_Then _root_.Perennial.EtcdGrove.client.v3.txn.wp_Else wp_Compare
      _root_.Perennial.EtcdGrove.CreateRevision.wp_proof _root_.Perennial.EtcdGrove.WithLease.wp_proof
      _root_.Perennial.EtcdGrove.client.v3.wp_OpPut _root_.Perennial.EtcdGrove.client.v3.wp_OpGet
      _root_.Perennial.EtcdGrove.time.Now.wp_atomic _root_.Perennial.time.Time.wp_Before
      (grantPromise_law_holds (_root_.Perennial.EtcdGrove.etcd_dist.view.Lease_GrantLive_dist.wp_proof
        _root_.Perennial.EtcdGrove.client.v3.lessor.wp_Grant))
      _root_.Perennial.EtcdGrove.client.v3.txn.wp_Commit)
    (_root_.Perennial.EtcdGrove.leasetiming.cache.put.wp_proof
      _root_.Perennial.EtcdGrove.leasetiming.cache.entryOf.wp_proof wp_ctx
      _root_.Perennial.EtcdGrove.leasetiming.own.wp_proof
      (_root_.Perennial.EtcdGrove.leasetiming.ownLost.wp_proof
        _root_.Perennial.EtcdGrove.ResponseOp.GetResponseRange.wp_proof)
      _root_.Perennial.EtcdGrove.client.v3.kv.wp_Txn _root_.Perennial.EtcdGrove.client.v3.txn.wp_If
      _root_.Perennial.EtcdGrove.client.v3.txn.wp_Then _root_.Perennial.EtcdGrove.client.v3.txn.wp_Else
      _root_.Perennial.EtcdGrove.client.v3.txn.wp_Commit wp_Compare _root_.Perennial.EtcdGrove.LeaseValue.wp_proof
      _root_.Perennial.EtcdGrove.client.v3.wp_OpPut _root_.Perennial.EtcdGrove.client.v3.wp_OpGet
      _root_.Perennial.EtcdGrove.time.Now.wp_atomic _root_.Perennial.time.Time.wp_Before)
    (_root_.Perennial.EtcdGrove.leasetiming.cache.renew.wp_proof
      _root_.Perennial.EtcdGrove.leasetiming.cache.entryOf.wp_proof wp_ctx wp_guaranteed
      _root_.Perennial.EtcdGrove.time.Now.wp_atomic _root_.Perennial.time.Time.wp_Before
      _root_.Perennial.EtcdGrove.time.Time.After.wp_proof
      (keepAliveOnce_law_holds _root_.Perennial.EtcdGrove.client.v3.lessor.wp_KeepAliveOnce))
    (_root_.Perennial.EtcdGrove.leasetiming.cache.release.wp_proof
      _root_.Perennial.EtcdGrove.leasetiming.cache.entryOf.wp_proof wp_ctx
      (revoke_law_holds (_root_.Perennial.EtcdGrove.etcd_dist.view.Lease_RevokeLive_dist.wp_proof
        _root_.Perennial.EtcdGrove.client.v3.lessor.wp_Revoke)))
    wp_idle

/-- The writer machine's operation (`WriterOp`), linked. -/
theorem wp_WriterOp (γ : LtNames) :
    _root_.Perennial.EtcdGrove.leasetiming.WriterOp.spec (GF := GF) (hG := hG) (fun _ => ltUpd γ ltEop)
      (ltNodeShare γ) :=
  _root_.Perennial.EtcdGrove.leasetiming.WriterOp.wp_proof γ wp_ctx
    _root_.Perennial.EtcdGrove.leasetiming.own.wp_proof wp_idle _root_.Perennial.EtcdGrove.client.v3.kv.wp_Get
    _root_.Perennial.EtcdGrove.client.v3.kv.wp_Txn _root_.Perennial.EtcdGrove.client.v3.txn.wp_If
    _root_.Perennial.EtcdGrove.client.v3.txn.wp_Then _root_.Perennial.EtcdGrove.client.v3.txn.wp_Commit wp_Compare
    _root_.Perennial.EtcdGrove.CreateRevision.wp_proof _root_.Perennial.EtcdGrove.client.v3.wp_OpPut

/-- **The client machines' `Node`, linked** (#90): `Node.specSvc` (`Node.wp_proofSvc`) over the linked operations
`wp_CacheOp`/`wp_WriterOp`, at class T's slot update and node share. -/
theorem wp_Node : _root_.Perennial.EtcdGrove.leasetiming.Node.spec (GF := GF) (hG := hG) :=
  _root_.Perennial.EtcdGrove.leasetiming.Node.wp_proof (fun γ =>
    _root_.Perennial.EtcdGrove.leasetiming.Node.wp_proofSvc (fun _ => ltUpd γ ltEop) (ltNodeShare γ)
      _root_.Perennial.EtcdGrove.etcdstart.zap.wp_NewNop _root_.Perennial.EtcdGrove.etcdstart.wp_NewClients
      _root_.Perennial.EtcdGrove.leasetiming.Rotate.wp_proof wp_Codec wp_Attempt
      _root_.Perennial.EtcdGrove.remote.wp_ServeClient (wp_CacheOp γ) (wp_WriterOp γ))

end linkedNode

end leasetiming
end EtcdGrove
end Perennial
