/-
The three-member catch-up check uses revocable leases. The first grant is live in the
final member's history. If a later listing omits it after recovery, a fresh grant
at the first member precedes the confirming listing there. The revocable cluster
requires distinct lease prefixes, checked by TestMemberIDs on the configured addresses.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.run

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_leasecatchup

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.Assumptions]

/-- See the file header. -/
abbrev Main.spec : Prop :=
  ∀ (N : Nat) (id₁ id₂ id₃ : w64) (ps : List w64) (ctxs : List (List w8)) (boot : List LogEntry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup ∗
      cluster3.startRes (GF := GF) clusterCfg ∗
      threadTok ∗ cluster3.premises clusterCfg N id₁ id₂ id₃ ps ctxs boot ∗
      ⌜cluster3.BootFacts id₁ id₂ id₃ ps ctxs boot⌝ ∗
      -- (per-type stage B3) with the levels of a thread token the members' gRPC runs use
      ⌜threadBound GF ≤ 2 ^ 28 ∧ srvLevels (GF := GF) ∧ receiptBound GF ≤ 2 ^ 48 ∧ receiptBound GF ≤ N + 1 ∧
        N + 7 + bootWB ≤ backend.wbInit⌝ ∗
      -- (#85) with the run's `httpmuxgo121` GODEBUG setting not `"1"` (`http.mux_handlerOk_spec`'s hypothesis)
      ⌜apply.backendUnderQuota ∧ grpcRepliesFit ∧ storage.diskOk ∧
        net.http.godebugHttpmuxgo121 ≠ go!"1"⌝ ∗
      ⌜leasePeersOk ∧ leaseIdsApart [id₁, id₂, id₃]⌝ ∗
      ⌜v3rpc.ServerMethodSets ∧ errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty⌝ }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.Main)) (Val #()))
  {{ RET #(); True }}

end spec

end etcd_leasecatchup
end EtcdGrove
end Perennial
