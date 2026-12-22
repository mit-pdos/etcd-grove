/-
`newUserClient(addr, name, pw)` (`examples/etcd/dist/client/auth.go`) and what its success says of the password
(#101 item 6's old-password check): `newUserClient.spec` (`newUserClient.lean`) at a lower bound of the requested
log, with the login's freshness (`loginFreshV`). For `aaPwRefused`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LoginFresh

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `newUserClient.spec` at a lower bound `L₀` of the requested log: `nil` also says that `pw` was accepted for
`name`, or auth was off, at a log extending `L₀` (`loginFreshV`). -/
abbrev newUserClient.specF : Prop :=
  ∀ [π : NetProtoGS] (addr name pw : GoString) (V : WEnv GF) (Γ : DistView)
    (L₀ : List EntryModel),
  threadBound GF ≤ 2 ^ 30 → plainEndpoint addr → strsSizeOk [name, pw] →
  name ≠ go!"" → pw ≠ go!"" →
  (∀ a b : w64, Γ.au a = Γ.au b → a = b) → Γ.auth = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ membersAt (Gg := hG.goose_globalGS) [addr] Γ ∗
      monoListLbOwn Γ.kv.rlog L₀ }}
    (App (App (App (Val (@! client.newUserClient)) (Val #addr)) (Val #name)) (Val #pw))
  {{ (cl : Loc) (err : GoInterface), RET (PairV #cl #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ cfg : go_etcd_io.etcd.client.v3.Config,
          userCli cl addr V Γ cfg ∗ ⌜principalOf cfg = some name⌝ ∗ authon.loginFreshV Γ L₀ name pw) ∨
        ⌜err ≠ GoInterface.nil ∧ cl = null⌝) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
