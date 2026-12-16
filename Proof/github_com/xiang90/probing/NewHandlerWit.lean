/-
**The witness of `probing.NewHandler.implOk`, consistency-only** (etcd-grove#94 pinH H1v, 2026-12-16; the reading:
`Proof/net/http/Interp.lean`): its statement with the predicate record read as `http.httpPredsInterp` and the
`opaque` body `NewHandler.impl` replaced by the model `newHandlerModel`, Go's body. Untrusted. The handler claim
(`http.handlerForP`) holds vacuously: its triple assumes a `reqAtP`, whose `srvHanded` reads `False` (no server
accepts a connection in this reading, `Proof/net/http/WitSrv.lean`).
-/
module

public import Proof.github_com.xiang90.probing.NewHandler
public import Proof.net.http.WitSrv

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open scoped http

section models
variable [GooseExts] [GoGlobalContext]

/-- **`probing.NewHandler()`'s model**: its body, `return &httpHealth{}` as an `http.Handler` (probing
`a49e3df8f510` `server.go:9-11`), the zero `httpHealth`. -/
def probing.newHandlerModel : val :=
  LamV BAnon
    (App (Val (GoInstruction (Convert (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty)
        _root_.Perennial.net.http.Handler.ty)))
      (App (Val (GoInstruction (GoAlloc _root_.Perennial.github_com.xiang90.probing.httpHealth.ty)))
        (App (Val (GoInstruction (GoZeroVal _root_.Perennial.github_com.xiang90.probing.httpHealth.ty))) (Val #()))))

end models

section witness
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

include sem in
/-- `probing.NewHandler.implOk`'s witness (model `probing.newHandlerModel`): a fresh `*httpHealth`, a pointer handler
(`http.handlerRegOk_ptr`), whose handler claim is vacuous (`http.reqAtP_interp_false`). -/
theorem probing.NewHandler.implOk_witness [_root_.Perennial.github_com.xiang90.probing.Assumptions]
    [_root_.Perennial.net.http.Assumptions] :
    probing.NewHandler.implSpecP (GF := GF) (hG := hG) probing.newHandlerModel
      (httpPredsInterp : http.HttpPreds GF) := by
  wp_start
  wp_alloc l as Hl
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; exact http.handlerRegOk_ptr _ _
  imodintro
  iintro %H %a %Rs %pats %pat - -
  dsimp only [http.handlerForP]
  iexists _
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %wi %r %R %γk %rd Hr
  iexfalso
  iapply http.reqAtP_interp_false $$ Hr

end witness

end EtcdGrove
end Perennial
