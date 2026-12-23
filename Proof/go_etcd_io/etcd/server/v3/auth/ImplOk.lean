/-
**auth's names-only functions and methods over `opaque` bodies** (etcd-grove#94 N7, 2026-12-15;
coordinator-E's batch plan 7742304004 and option (a) 7742572960). Each function the proofs call but goose
does not translate, whose axiom named the table entry (`X.wp_proof`), is goose `trusted`
(`Code/go_etcd_io/etcd/server/v3/auth.toml`): its body is an `opaque X.impl`
(`TrustedCode/go_etcd_io/etcd/server/v3/auth.lean`), the same in every semantics instance, to which the
package's `Assumptions` pin the entry (`FuncUnfold`, `MethodUnfold (ptr authStore)`). `X.implSpec impl` is
`X.spec` with the body `impl` in place of the entry, the axiom `X.implOk` is `X.implSpec X.impl`, and
`X.wp_proof : X.spec` (the files `<X>.lean`) is a theorem from it. Witnesses: `ImplOkWitness.lean`, one
per axiom (`notes/axiom-review/pinN7-auth.md`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.redactToken
public import Spec.go_etcd_io.etcd.server.v3.auth.newTokenProviderJWT
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__AuthInfoFromTLS

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth

section redact
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `auth.redactToken.spec` of the body `impl` in place of the table entry (etcd-grove#94 N7). -/
abbrev auth.redactToken.implSpec (impl : val) : Prop :=
  ∀ (token : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth }}
    (App (Val impl) (Val #token))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- The trust boundary of `redactToken` (until etcd-grove#94 N7 the axiom `auth.redactToken.wp_proof`,
over the table entry); see its spec's docstring (`Spec/go_etcd_io/etcd/server/v3/auth/redactToken.lean`). -/
axiom auth.redactToken.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.auth.Assumptions] : auth.redactToken.implSpec (GF := GF) (hG := hG) redactToken.impl

end redact

section jwt
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `auth.newTokenProviderJWT.spec` of the body `impl` in place of the table entry (etcd-grove#94 N7). -/
abbrev auth.newTokenProviderJWT.implSpec (impl : val) : Prop :=
  ∀ (lg m : Loc) (mm : GMap GoString GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOrNil lg ∗ m ↦$ mm }}
    (App (App (Val impl) (Val #lg)) (Val #m))
  {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); True }}

variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

include sem in
/-- The trust boundary of `newTokenProviderJWT` (until etcd-grove#94 N7 the axiom
`auth.newTokenProviderJWT.wp_proof`, over the table entry); see its spec's docstring
(`Spec/go_etcd_io/etcd/server/v3/auth/newTokenProviderJWT.lean`). -/
axiom auth.newTokenProviderJWT.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.auth.Assumptions] :
    auth.newTokenProviderJWT.implSpec (GF := GF) (hG := hG) newTokenProviderJWT.impl

end jwt

section tls
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `auth.authStore.AuthInfoFromTLS.spec` of the body `impl` in place of the table entry
(etcd-grove#94 N7). -/
abbrev auth.authStore.AuthInfoFromTLS.implSpec (impl : val) : Prop :=
  ∀ (st : Loc) (R : IProp GF) (M : auth.AuthMode) (ctx : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ authInv st R M ∗
      peer.peerCtxOk ctx ∗ metadata.incomingCtxOk ctx }}
    (App (App (Val impl) (Val #st)) (Val #(GoInterface.ok ctx)))
  {{ (a : Loc), RET #a; authInfoRO a }}

include sem in
/-- The trust boundary of `(*authStore).AuthInfoFromTLS` (until etcd-grove#94 N7 the axiom
`auth.authStore.AuthInfoFromTLS.wp_proof`, over the table entry); see its spec's docstring
(`Spec/go_etcd_io/etcd/server/v3/auth/authStore__AuthInfoFromTLS.lean`). Its post `authInfoRO` bounds the user name by
`userNameMax` = `2 ^ 19` bytes (landing B1 of #91, 2026-12-23): a certificate message is at most `2 ^ 18` bytes (go1.27.3
`crypto/tls`, `common.go:72`, `conn.go:1099-1113`), and decoding an old string type at most doubles a name (`crypto/x509`,
`parser.go:61`); in our deployments the result is always `nil`. -/
axiom auth.authStore.AuthInfoFromTLS.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.auth.Assumptions] :
    auth.authStore.AuthInfoFromTLS.implSpec (GF := GF) (hG := hG) authStore.AuthInfoFromTLS.impl

end tls

end EtcdGrove
end Perennial
