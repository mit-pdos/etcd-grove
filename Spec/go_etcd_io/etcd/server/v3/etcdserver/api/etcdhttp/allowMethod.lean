/-
`allowMethod(w, r, m)` (`server/etcdserver/api/etcdhttp/utils.go:28-35`; #85, 2026-12-04): `true` when
the request's method is `m`, the writer untouched; else `Allow: m` set and a `405` written
(`http.Error`), which the protocol must admit with the headers then set. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.net.http.Boundary

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- See the file header. The premise: on another method, the protocol admits the `405` and the
headers `hs` with `Allow` set to `m`, which Go carries unchanged. -/
abbrev etcdhttp.allowMethod.spec : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName)
    (rd : GoInterface) (hs : List (GoString × GoString)) (m : GoString),
  (R.meth ≠ m → (⊢ (H.proto a).resp R γk (W64 405) (go!"Method Not Allowed" ++ [W8 10])) ∧
    (H.proto a).rhdr R (http.hdrSet hs go!"Allow" m) ∧ http.respHdrsOk (http.hdrSet hs go!"Allow" m)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      http.reqAt r R rd ∗ http.respWriter H (GoInterface.ok wi) a R γk none [] ∗
      http.respHdrs (GoInterface.ok wi) hs }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.allowMethod))
      (Val #(GoInterface.ok wi))) (Val #r)) (Val #m))
  {{ (ok : Bool), RET #ok;
      (⌜ok = true ∧ R.meth = m⌝ ∗ http.respWriter H (GoInterface.ok wi) a R γk none [] ∗
        http.respHdrs (GoInterface.ok wi) hs) ∨
      (⌜ok = false ∧ R.meth ≠ m⌝ ∗
        http.respWriter H (GoInterface.ok wi) a R γk (some (W64 405))
          (go!"Method Not Allowed" ++ [W8 10])) }}

end spec

end EtcdGrove
end Perennial
