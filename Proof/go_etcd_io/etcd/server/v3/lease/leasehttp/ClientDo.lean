/-
`leasehttp.ClientDo.spec`, assumed: a trust-boundary contract of Go's `net/http` client (T1 (A) of
`notes/ttlhttp-plan.md`; its statement file's docstring says why it holds). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `leasehttp.ClientDo.spec` of the body `impl` in place of `(*Client).Do`'s entry (etcd-grove#94 N2). -/
abbrev leasehttp.ClientDo.implSpec (impl : val) : Prop :=
  ∀ (H : http.HttpNet GF) (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (cr : GoFunc)
      (r : Loc) (R : http.HReq) (γk : GName) (bs : List w8) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ http.clientAt c rt (W64 0) cr ∗
          http.redirLastOk cr ∗ http.roundTripperOk H rt ∗ leasehttp.doReq r R (.fixed bs) ctx cd ∗
          http.reqSendOk H R γk (.fixed bs) ∗ http.reqTicket γk ∗
          http.httpProtoAt R.host (H.proto R.host) ∗ □ (H.proto R.host).req R γk }}
        (App (App (Val impl) (Val #c)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          leasehttp.doResp H R γk ctx resp err }}

/-- `Client.Do` of `leasehttp`'s client (trust boundary; review `notes/axiom-review/leasehttp-clientdo.md`). -/
axiom leasehttp.ClientDo.implOk [_root_.Perennial.go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions] : leasehttp.ClientDo.implSpec (GF := GF) (hG := hG)
  _root_.Perennial.net.http.Client.Do.impl

/-- `leasehttp.ClientDo.spec` from `leasehttp.ClientDo.implOk`, on the body net/http's `Assumptions` pin
`(*Client).Do` to (etcd-grove#94 N2, 2026-12-15; until then this was the axiom, naming the method table's
entry). -/
theorem leasehttp.ClientDo.wp_proof [package_sem : _root_.Perennial.net.http.Assumptions] :
    leasehttp.ClientDo.spec (GF := GF) (hG := hG) := by
  intro H c rt ti cr r R γk bs ctx cd h1 h2
  wp_start as Hpre
  wp_apply (leasehttp.ClientDo.implOk H c rt ti cr r R γk bs ctx cd h1 h2) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
