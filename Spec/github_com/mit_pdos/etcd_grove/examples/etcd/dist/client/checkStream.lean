/-
`checkStream(cli, rev)` (`examples/etcd/dist/client/compact.go`, #101 item 7, approved Go `fa0b3dbaa2f`): a
`GetStream` of compact's prefix at revision `rev` with a random limit, merged (`GetStreamToGetResponse`), and a
`Get` of the same range at `rev`, panicking if they differ in `Count`, `More` or a key-value.
Lean-first (no Rocq counterpart).

**The triple:** from `RunCompact`'s client of endpoints serving the cluster's auth-off view `Γ` (`isNewClient`,
dialing with no proxy, `membersAt`; the table's `RangeStream` entry, `etcdRangeStreamSpecV`), a positive `rev`, the
KV invariant (`kvInv`: the stream's read is a model of the cluster's log, which the shared history follows) and
compact's prefix and invariant (its read update), it returns (it does not panic).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactWorkDefs
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev checkStream.spec : Prop :=
  ∀ [π : NetProtoGS] (cl : Loc) (rev : w64) (eps : List GoString) (t : GName) (V0 : WEnv GF) (Γ : DistView)
    (γr : ServerRaftNames) (γ γF γh : GName) (σ₀ : KVState),
  0 < sint.Z rev → Γ.auth = false → errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ isNewClient cl eps (tableWEnv Γ eps t V0) ∗ auth.modeTag t auth.AuthMode.off ∗ ⌜eps ≠ []⌝ ∗
      clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ kvInv (Gg := hG.goose_globalGS) γr Γ.kv ∗
      kvPfxH (Gg := hG.goose_globalGS) Γ.kv compactPfx γ cwOk γh σ₀ ∗
      cwInv (Gg := hG.goose_globalGS) γ γF }}
    (App (App (Val (@! client.checkStream)) (Val #cl)) (Val #rev))
  {{ (b : Bool), RET #b; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
