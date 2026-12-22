/-
**The gRPC Auth service** (the auth plan's A3, the API layer, 2026-10-24; `notes/auth-plan.md`):
`auth.go`'s `AuthServer`, whose seventeen methods call the server's method of the same name
through the `Authenticator` interface and pass its error through `togRPCError`. Lean-first (no
Rocq counterpart); the server side is `etcdserver/AuthEntry.lean`.

**The object** (`authServerIs p s`, persistent): the `*AuthServer` `p` whose `authenticator` is the
server `s` (`NewAuthServer`'s `&AuthServer{authenticator: s}`).

**The inner call as a contract** (`authInnerOk s m ctx r P Q`): the server's method `m` on `(ctx,
r)` over the caller's `P`, answering as the entry points do (`authEntryOut Q`, with an error the
apply package's facts describe); the wrapper's outcome (`authWrapOut Q resp err`): the server's
response with `Q resp nil`, or `nil` and a non-nil error (`togRPCError`'s) with `Q null` of the
server's error. As the maintenance wrappers' (`InvAuthAdmin.lean`), the gRPC layer's proof is
closed over the server's contract; the entry points' own specs are the server's
(`Spec/.../etcdserver/EtcdServer__AuthEnable.lean`, ...).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvAuthAdmin
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthEntry

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `*AuthServer` `p`** (read-only): its `authenticator` is the server `s`. -/
def authServerIs (p s : Loc) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer go!"authenticator" p ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface))

instance authServerIs_persistent (p s : Loc) : Persistent (authServerIs (GF := GF) p s) := by
  unfold authServerIs; infer_instance

/-- **The server's method `m` on `(ctx, r)`, as a contract** (persistent): over the caller's `P`,
answering as the entry points do (`authEntryOut Q`). -/
def authInnerOk (s : Loc) (m : GoString) (ctx : GoInterface) (r : Loc) (P : IProp GF)
    (Q : Loc → GoInterface → IProp GF) : IProp GF :=
  iprop({{ P }} (App (App (Val (srvM s m)) (Val #ctx)) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); applyErrIs err ∗ authEntryOut Q resp err }})

instance authInnerOk_persistent (s : Loc) (m : GoString) (ctx : GoInterface) (r : Loc)
    (P : IProp GF) (Q : Loc → GoInterface → IProp GF) : Persistent (authInnerOk s m ctx r P Q) := by
  unfold authInnerOk; infer_instance

/-- **A wrapper's outcome**: the server's response with `Q resp nil`, or `nil` and a non-nil error
(one grpc's server handles, `srvErrOk`: a `status` error, k8s etcd3 7c, HS-6, or a `%w` chain to a
context error, errorf-wrap) with `Q null` of the
server's (non-nil) error. -/
def authWrapOut (Q : Loc → GoInterface → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ Q resp GoInterface.nil) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗
      ∃ e0 : GoInterface, ⌜e0 ≠ GoInterface.nil⌝ ∗ Q null e0))

open Iris.ProofMode in
/-- A wrapper's error is one grpc's `status.FromError` accepts (`nil` on success). -/
theorem authWrapOut_srvErrOk (Q : Loc → GoInterface → IProp GF) (resp : Loc) (err : GoInterface) :
    authWrapOut Q resp err ⊢ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ authWrapOut Q resp err := by
  iintro Hout
  iunfold authWrapOut at Hout
  icases Hout with (⟨%Hn, HQ⟩ | ⟨%Hn, #Hse, HQ⟩)
  · subst Hn
    isplitr
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
    iunfold authWrapOut; ileft; iframe HQ; ipureintro; rfl
  · iframe Hse
    iunfold authWrapOut; iright; iframe HQ Hse; ipureintro; exact Hn

/-- **`authWrapOut`, keeping what `togRPCError` made of the server's error** at the message property `P`
(`grpcErrOut`; #84 part 2 (W3)): `Authenticate`'s, whose caller tells `ErrAuthNotEnabled`'s description
from the others'; (#84 part 2 F1) with the caller's hint `L` of the server's error. -/
def authWrapOutP (P : GoString → Prop) (L : GoInterface → Prop) (Q : Loc → GoInterface → IProp GF)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ Q resp GoInterface.nil) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗
      ∃ e0 : GoInterface, ⌜e0 ≠ GoInterface.nil⌝ ∗ Q null e0 ∗ grpcErrOut P e0 err (L e0)))

open Iris.ProofMode in
/-- `authWrapOutP` forgets to `authWrapOut`. -/
theorem authWrapOut_of_P (P : GoString → Prop) (L : GoInterface → Prop) (Q : Loc → GoInterface → IProp GF)
    (resp : Loc) (err : GoInterface) :
    authWrapOutP P L Q resp err ⊢ authWrapOut Q resp err := by
  iintro Hout
  iunfold authWrapOutP at Hout
  iunfold authWrapOut
  icases Hout with (⟨%Hn, HQ⟩ | ⟨%Hn, #Hse, %e0, %He0, HQ, -⟩)
  · ileft; iframe HQ; ipureintro; exact Hn
  · iright; iframe Hse; isplitr
    · ipureintro; exact Hn
    iexists e0; iframe HQ; ipureintro; exact He0

/-- **What a wrapper's caller is told of an error, `Qe`, is what `togRPCError` makes of the server's** (persistent;
#101 item 6, 2026-12-22): of each server error `e0`, with `Q null e0`, the caller chooses the message property `Pm`
and the hint `L` `togRPCError` takes (`togRPCError.spec`), and gets `Qe` of the error `e` it returns (`grpcErrOut`).
Chosen per error: an error after which the caller's resource is given back needs no message, another only that its
message is no refusal's. -/
def authErrGives (Q : Loc → GoInterface → IProp GF) (Qe : GoInterface → IProp GF) : IProp GF :=
  iprop(□ ∀ e0 : GoInterface, ⌜e0 ≠ GoInterface.nil⌝ -∗ srvErrIs e0 -∗ Q null e0 -∗
    ∃ (Pm : GoString → Prop) (L : Prop), errMsgUnlisted e0 Pm ∗ □ (⌜L⌝ -∗ notCtxTree e0) ∗
      (∀ e : GoInterface, ⌜e ≠ GoInterface.nil⌝ -∗ grpcErrOut Pm e0 e L -∗ Qe e))

instance authErrGives_persistent (Q : Loc → GoInterface → IProp GF) (Qe : GoInterface → IProp GF) :
    Persistent (authErrGives Q Qe) := by
  unfold authErrGives; infer_instance

/-- **A wrapper's outcome, told what its error gives** (#101 item 6, 2026-12-22): the server's response with
`Q resp nil`, or `nil` and a non-nil error grpc's server handles (`srvErrOk`) with `Qe` of it (`authErrGives`).
`authWrapOut` is the case that keeps only the server's error (`authWrapOut_of_W`). -/
def authWrapOutW (Q : Loc → GoInterface → IProp GF) (Qe : GoInterface → IProp GF) (resp : Loc)
    (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ Q resp GoInterface.nil) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ Qe err))

/-- What `authWrapOut` says of an error: some server error, with `Q null` of it. -/
def authErrSome (Q : Loc → GoInterface → IProp GF) : IProp GF :=
  iprop(∃ e0 : GoInterface, ⌜e0 ≠ GoInterface.nil⌝ ∗ Q null e0)

open Iris.ProofMode in
/-- `authErrSome` asks nothing of the caller. -/
theorem authErrGives_some (Q : Loc → GoInterface → IProp GF) :
    ⊢ authErrGives Q (fun _ => authErrSome Q) := by
  unfold authErrGives authErrSome
  iintro !> %e0 %h0 #Hs HQ
  iexists (fun _ => True), False
  isplitr
  · iapply errMsgUnlisted_of_srvErrIs_of e0 _ (fun _ => trivial) $$ Hs
  isplitr
  · iintro !> %hF; exact hF.elim
  iintro %e - -
  iexists e0
  iframe HQ
  ipureintro; exact h0

open Iris.ProofMode in
/-- `authWrapOutW` forgets to `authWrapOut`. -/
theorem authWrapOut_of_W (Q : Loc → GoInterface → IProp GF) (Qe : GoInterface → IProp GF)
    (h : ∀ e, Qe e ⊢ authErrSome Q) (resp : Loc) (err : GoInterface) :
    authWrapOutW Q Qe resp err ⊢ authWrapOut Q resp err := by
  iintro Hout
  iunfold authWrapOutW at Hout
  iunfold authWrapOut
  icases Hout with (⟨%Hn, HQ⟩ | ⟨%Hn, #Hse, HQ⟩)
  · ileft; iframe HQ; ipureintro; exact Hn
  · iright; iframe Hse; isplitr
    · ipureintro; exact Hn
    ihave HQ := h err $$ HQ
    iunfold authErrSome at HQ
    iexact HQ

end defs

section specs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The spec of the `*AuthServer`'s method `m`, told what its error gives** (#101 item 6, 2026-12-22): every
`AuthServer.<M>.spec` that answers `authWrapOutW` is this at its name. -/
abbrev authWrapSpecW (m : GoString) : Prop :=
  ∀ (p s : Loc) (ctx : GoInterfaceOk) (r : Loc) (P : IProp GF) (Q : Loc → GoInterface → IProp GF)
    (Qe : GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      authServerIs p s ∗ P ∗ authInnerOk s m (GoInterface.ok ctx) r P Q ∗ authErrGives Q Qe }}
    (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! m))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); authWrapOutW Q Qe resp err }}

/-- **The spec of the `*AuthServer`'s method `m` that keeps only the server's error** (`authWrapOut`). -/
abbrev authWrapSpec (m : GoString) : Prop :=
  ∀ (p s : Loc) (ctx : GoInterfaceOk) (r : Loc) (P : IProp GF) (Q : Loc → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      authServerIs p s ∗ P ∗ authInnerOk s m (GoInterface.ok ctx) r P Q }}
    (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthServer.ty @!! m))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); authWrapOut Q resp err }}

open Iris.ProofMode in
/-- **`authWrapSpecW` implies `authWrapSpec`**: at the property that asks nothing (`authErrGives_some`). -/
theorem authWrapSpec_of_W (m : GoString) (h : authWrapSpecW (GF := GF) (hG := hG) m) :
    authWrapSpec (GF := GF) (hG := hG) m := by
  intro p s ctx r P Q
  iintro %Φ ⟨#Pv, #Has, HP, #Hin⟩ HΦ
  ihave #Hg := authErrGives_some Q
  iapply (h p s ctx r P Q (fun _ => authErrSome Q)) $$ [HP]
  · iframe # HP
  inext
  iintro %resp %err Hout
  iapply HΦ
  iapply authWrapOut_of_W Q _ (fun _ => .rfl) resp err $$ Hout

end specs

end v3rpc
end EtcdGrove
end Perennial
