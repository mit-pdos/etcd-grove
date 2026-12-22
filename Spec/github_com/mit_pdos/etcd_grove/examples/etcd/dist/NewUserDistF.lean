/-
`clientv3.New(cfg)` with a user name, across machines, auth on, and what its success says of the password (#101 item
6's old-password check): `New_user_dist.spec` (`NewUserDist.lean`) at a caller's lower bound `L₀` of the requested log,
whose success also gives `loginFreshV Γ L₀ name password`: at a log extending `L₀` auth was off or the user's stored
password accepted this one. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LoginFresh

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **`New_user_dist.specF`**: `New_user_dist.spec`, its success also the login's freshness since `L₀`. -/
abbrev New_user_dist.specF : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] [NetProtoGS] (cfg : go_etcd_io.etcd.client.v3.Config)
    (eps : List GoString) (V : WEnv GF) (Γ : DistView) (L₀ : List EntryModel),
  Γ.auth = true → principalOf cfg = some cfg.Username' → cfg.Username' ≠ [] → cfg.Password' ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗
      clientCfgOk cfg eps ∗ ⌜strsSizeOk [cfg.Username', cfg.Password']⌝ ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ monoListLbOwn Γ.kv.rlog L₀ }}
    (App (Val (@! go_etcd_io.etcd.client.v3.New)) (Val #cfg))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ isNewClient cl eps V ∗ clientF cl go!"cfg" ↦□ cfg ∗
          userTokAt cl eps Γ cfg ∗ authon.loginFreshV Γ L₀ cfg.Username' cfg.Password') ∨
        ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

end spec

end authd
end etcd_dist
end EtcdGrove
end Perennial
