/-
**clientv3's names-only functions and method over `opaque` bodies** (etcd-grove#94 N6, 2026-12-15;
coordinator-E's batch plan 7742304004 and option (a) 7742572960). Each function the proofs call but goose
does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/go_etcd_io/etcd/client/v3.toml`): its body is an `opaque X.impl`
(`TrustedCode/go_etcd_io/etcd/client/v3.lean`), the same in every semantics instance, to which the
package's `Assumptions` pin the entry (`FuncUnfold`, `MethodUnfold (ptr Client)`). `X.implSpec impl` is
`X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is `X.implSpec X.impl`, and
`X.wp_proof : X.spec` (the files `<X>.lean`) is a theorem from it. Witnesses: `ImplOkWitness.lean`
(`Client.Close`); `streamKeyFromCtx` needs a shared model (`notes/axiom-review/pinN6-clientv3.md`).
(pinEb, 2026-12-16, etcd-grove#94 7785211878) `WithRequireLeader` and `withVersion` are no longer `trusted`: goose
translates their bodies (`Code/go_etcd_io/etcd/client/v3/chunk4.lean`, `WithRequireLeader.impl` and
`withVersion.impl`, etcd `client/v3/ctx.go:28-51`). (pinEr, 2026-12-16) Their two axioms are gone: both are
proved over the translated bodies (`withVersion.lean`, `WithRequireLeader.lean`), once Perennial's `isContext`
carried its innermost `*cancelCtx` in the chain form (perennial#756; the ledger, "`withVersion`/`WithRequireLeader`
trust-boundary specs not provable over their bodies").
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.go_etcd_io.etcd.client.v3.streamKeyFromCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client
open go_etcd_io.etcd.cache.v3 (statusErrOk)

section close
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `Client.Close.spec` of the body `impl` in place of the table entry (etcd-grove#94 N6). -/
abbrev Client.Close.implSpec (impl : val) : Prop :=
  ∀ (c : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ clientCoreAt c }}
    (App (App (Val impl) (Val #c)) (Val #()))
  {{ (err : GoInterface), RET #err; True }}

include sem in
/-- The trust boundary of `Client.Close` (until etcd-grove#94 N6 the axiom `Client.Close.wp_proof`, over the
table entry); see its docstring (`Proof/go_etcd_io/etcd/client/v3/Client__Close.lean`). -/
axiom Client.Close.implOk [_root_.Perennial.go_etcd_io.etcd.client.v3.Assumptions] : Client.Close.implSpec (GF := GF) (hG := hG) go_etcd_io.etcd.client.v3.Client.Close.impl

end close

section streamKey
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `streamKeyFromCtx.spec` of the body `impl` in place of the table entry (etcd-grove#94 N6). -/
abbrev streamKeyFromCtx.implSpec (impl : val) : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (md : Option (GoString → Option (List GoString))),
  {{ EtcdGrove.context.watchCtx ctx cd ∗ metadata.outMD ctx md }}
    (App (Val impl) (Val #(GoInterface.ok ctx)))
  {{ RET #(streamKeyOf md); True }}

/-- The trust boundary of `streamKeyFromCtx` (until etcd-grove#94 N6 the axiom `streamKeyFromCtx.wp_proof`,
over the table entry); see its spec's docstring (`Spec/go_etcd_io/etcd/client/v3/streamKeyFromCtx.lean`). -/
axiom streamKeyFromCtx.implOk [_root_.Perennial.go_etcd_io.etcd.client.v3.Assumptions] : streamKeyFromCtx.implSpec (GF := GF) (hG := hG) go_etcd_io.etcd.client.v3.streamKeyFromCtx.impl

end streamKey


end EtcdGrove
end Perennial
