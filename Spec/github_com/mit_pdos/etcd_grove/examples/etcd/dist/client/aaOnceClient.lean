/-
`aaOnceClient(addr, name, pw)` (`examples/etcd/dist/client/authadmin.go`): `newUserClient`'s configuration with
`MaxUnaryRetries: 1`, for a user (`name`, `pw` not empty) or anonymous (both empty): the client of `addr` as
`newUserClient`'s (`userCli`), its principal, and that its calls make one attempt (`onceClient`). Over
`New_user_dist.specO` / `New_anon_dist.specO`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseDefs
public import Proof.go_etcd_io.etcd.client.v3.InvOnce

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `newUserClient(addr, name, pw)`, auth on, `addr` serving a member of the view: `nil` and a user client
of `addr` (`userCli`) whose principal is `name`; or an error and `null`. -/
abbrev aaOnceClient.spec : Prop :=
  ∀ [π : NetProtoGS] (addr name pw : GoString) (V : WEnv GF) (Γ : DistView),
  threadBound GF ≤ 2 ^ 30 → plainEndpoint addr → strsSizeOk [name, pw] →
  ((name = go!"" ∧ pw = go!"") ∨ (name ≠ go!"" ∧ pw ≠ go!"")) →
  (∀ a b : w64, Γ.au a = Γ.au b → a = b) → Γ.auth = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ membersAt (Gg := hG.goose_globalGS) [addr] Γ }}
    (App (App (App (Val (@! client.aaOnceClient)) (Val #addr)) (Val #name)) (Val #pw))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ cfg : go_etcd_io.etcd.client.v3.Config,
          userCli cl addr V Γ cfg ∗ onceClient cl ∗
          ⌜principalOf cfg = if name = go!"" then none else some name⌝) ∨
        ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
