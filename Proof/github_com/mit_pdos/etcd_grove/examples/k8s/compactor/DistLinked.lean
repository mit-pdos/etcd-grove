/-
The compactor package's export (`examples/k8s/compactor/export.go`) linked for `examples/k8s/dist` (K11 of
`notes/k8s-dist-k11.md`, "K12: linking WriterAt, CheckLog, Sample", step 2), by hand as `MainLinked.lean`:
`WriterAt`, `CheckLog`, `Sample`, `NewOwn` and `NewShared` applied to the linked results of `context`, `strconv`,
clientv3 (`kv.Get` through its `Link.lean`, the client's `Put` law) and Kubernetes' compactor (etcd3's `Link.lean`).
The dist assembly (K12 S8) passes them to `CompactorNode`'s and `RunCompactor`'s proofs, which take the specs.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.WriterAt
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.CheckLog
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Sample
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NewOwn
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NewShared
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Link
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.ClientPutGet
public import Proof.strconv.Itoa
public import Proof.strconv.ParseInt
public import Perennial.Proof.context.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [sync_sem : sync.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Assumptions]

theorem k8s_compactor.wp_WriterAt [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : k8s_compactor.WriterAt.spec (GF := GF) (hG := hG) :=
  k8s_compactor.WriterAt.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof
    context.wp_ErrAny strconv.Itoa.wp_proof client.client_Put_kv_law_holds

theorem k8s_compactor.wp_CheckLog : k8s_compactor.CheckLog.spec (GF := GF) (hG := hG) :=
  k8s_compactor.CheckLog.wp_proof strconv.ParseInt.wp_proof

theorem k8s_compactor.wp_Sample [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : k8s_compactor.Sample.spec (GF := GF) (hG := hG) :=
  k8s_compactor.Sample.wp_proof k8s.compactor.wp_CompactRevision k8s.compactor.wp_Stop
    context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny client.v3.kv.wp_Get

theorem k8s_compactor.wp_NewOwn [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : k8s_compactor.NewOwn.spec (GF := GF) (hG := hG) :=
  k8s_compactor.NewOwn.wp_proof k8s.wp_NewCompactor

theorem k8s_compactor.wp_NewShared [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : k8s_compactor.NewShared.spec (GF := GF) (hG := hG) :=
  k8s_compactor.NewShared.wp_proof k8s.wp_StartCompactorPerEndpoint

end results

end EtcdGrove
end Perennial
