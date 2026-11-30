/-
`Sample(cli, c)` (`examples/k8s/compactor/export.go`; K11 of `notes/k8s-dist-k11.md`, design §2 and §4.1): `check`'s
first half on a compactor machine of the shared cluster: its compactor `c`'s `CompactRevision` sampled `samples`
times an interval apart, `Stop`, a last `CompactRevision`, then a latest `Get` of `compact_rev_key` and, if it
returned the key, a second one; it records the values in a `Log` and compares none. Lean-first.

**The triple:** with a compactor of the shared cluster (`isCompactor`, of any client `cl'`) at the lower bound `0`,
the client's KV handle at `dup = false` (`k8s_dist.clientKvOkNR`) at a member's KV names, a compactor machine's
share (`k8s_dist.cmpShare`, at the cluster's KV names) and the cluster's KV invariant (`kvInv`, for the read-side
law: a reached revision is at most a later read's), `Sample` returns a `Log` modelled by some `m`
(`k8s_compactor.logAt`) that `CheckLog` accepts (`LogOk m`), of the shape the code gives it (`LogShape m`:
`samples` samples, `Value` empty unless `HasKey`), which bounds its encoding (`k8s_dist.logBytes_length_le`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CmpInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.LogDefs
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_compactor

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]

/-- See the file header. -/
abbrev Sample.spec : Prop :=
  ∀ [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
    (cl : Loc) (γr : ServerRaftNames) (γk γkS : KVNames) (γ : k8s_dist.CNamesD) (c cl' : Loc)
    (γc : CompactorNames),
    kvSame γk γkS →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor ∗ levelTok 0 ∗
      (k8s_dist.clientKvOkNR cl γk ∗ k8s_dist.cmpShare γkS γ ∗ kvInv γr γkS ∗
        isCompactor c cl' γkS (fun _ => iprop(True)) γc ∗ compactRevLb γc (W64 0)) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Sample)) (Val #cl))
      (Val #(interface.mkOk (go.GoType.PointerType k8s_io.apiserver.pkg.storage.etcd3.compactor.ty)
        #c : GoInterface)))
  {{ (v : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log), RET #v; levelTok 0 ∗
      (∃ m : LogM, logAt v m ∗ ⌜LogOk m ∧ LogShape m⌝) }}

end spec

end k8s_compactor
end EtcdGrove
end Perennial
