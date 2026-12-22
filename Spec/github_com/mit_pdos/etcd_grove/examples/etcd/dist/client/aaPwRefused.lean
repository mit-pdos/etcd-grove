/-
`aaPwRefused(addr, name, pw, step)` (`examples/etcd/dist/client/authadmin.go`; #101 item 6): a new client of `name`
with password `pw` at `addr`, which must fail (a panic otherwise). Called for `w` after its password change (the
session `aaSess` after request 15), with a password that does not collide with the new one: a success would say
that `pw` was accepted, or auth off, at a log extending the session's (`newUserClient.specF`), which the session
refutes (`aaSess_oldpw_refused`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthLeaseDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AuthAdminDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev aaPwRefused.spec : Prop :=
  ∀ [π : NetProtoGS] (addr pw step : GoString) (V : WEnv GF) (Γ : DistView)
    (γR : ServerRaftNames) (γp γf : GName) (Lc : List EntryModel),
  threadBound GF ≤ 2 ^ 30 → plainEndpoint addr → strsSizeOk [go!"w", pw] → pw ≠ go!"" →
  (∀ a b : w64, Γ.au a = Γ.au b → a = b) → Γ.auth = true → γR.raft.log = Γ.kv.rlog →
  bcrypt.NoCollision pw go!"w-pw2" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ membersAt (Gg := hG.goose_globalGS) [addr] Γ ∗ aaSess Γ γR γp γf 16 Lc }}
    (App (App (App (App (Val (@! client.aaPwRefused)) (Val #addr)) (Val #(go!"w"))) (Val #pw)) (Val #step))
  {{ RET #(); levelTok 0 ∗ aaSess Γ γR γp γf 16 Lc }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
