/-
Lean-first (no Rocq counterpart).

# A server-streaming method's contract, as a generated handler calls it

The generated handler of a server-streaming method (`_KV_RangeStream_Handler`, `rpc_grpc.pb.go`)
receives the one request on grpc's raw server end (`RecvMsg` into a fresh message), then calls the
service's method with the request and the wrapped end (`&grpc.GenericServerStream[Req, Res]{...}`,
as `ServerStreamingServer[Res]`). `grpcSsMethodOk` is the method's side of that call, as
`grpcStreamHandlerOk` is a bidirectional method's: the wrapped end (`srvStreamIs`), the request
received (`Req.recv r v`, with the client's content `Up 0 v` and the receiver's token at `[v]`).

**Errors**: the handler returns `RecvMsg`'s error, `io.EOF`'s value among them, which is one grpc's
server takes (`eof_srvErrOk`; an `errors.New` error is one, `errStr_srvErrOk`; moved here from the
grpc driver's `svc/StreamDefs.lean`, which uses them too).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.errors.NewVar
public import Perennial.Proof.io.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A server-streaming method called with the first request and the wrapped stream** (I-N;
persistent): `h r st`, for the stream's names `γ`, its specification at the run's incoming metadata
(`grpcStreamSpecAt Spec ci γ Dn`), the resource `S`, the wrapped server end `st` (`srvStreamIs`), and
the request `r` received (`Req.recv r v`, with the client's content `Up 0 v` at its position 0, the
receiver's token at `[v]`), the sender's token at `[]` and the stream's auxiliary name unset
(`streamAuxTok`), as `grpcStreamHandlerOk`'s: returns an error grpc's server takes (`srvErrOk`) and `S`. -/
def grpcSsMethodOk {Req Rep : StreamMsg GF} (h : val) (S : IProp GF)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) : IProp GF :=
  iprop(□ ∀ (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (st : GoInterface) (r : Loc) (v : Req.M)
      (Φ : val → IProp GF),
    grpcStreamSpecAt Spec ci γ Dn -∗ S -∗ srvStreamIs st γ Req Rep Up Dn ci cd -∗
    Req.recv r v -∗ Up 0 v -∗ srvRecvTok (Req := Req) γ [v] -∗ srvSendTok (Rep := Rep) γ [] -∗
    streamAuxTok γ -∗
    ▷ (∀ err : GoInterface, go_etcd_io.etcd.cache.v3.srvErrOk err -∗ S -∗ Φ #err) -∗
    WP (App (App (Val h) (Val #r)) (Val #st)) {{ Φ }})

instance grpcSsMethodOk_persistent {Req Rep : StreamMsg GF} (h : val) (S : IProp GF)
    (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep) :
    Persistent (grpcSsMethodOk h S Up Spec) := by
  unfold grpcSsMethodOk; infer_instance

/-- **An `errors.New` error is one grpc's `status` takes** (`statusErrOk`): a `*errorString` is a
leaf without `Is` or `GRPCStatus` (`ErrorStringLeaf`), and its `Error()` returns its message. -/
theorem errStr_statusErrOk [_root_.Perennial.errors.Assumptions] (x : Loc) (msg : GoString) :
    (□ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
      WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
        go!"Error" #x)) (Val #())) {{ Φ }}) ⊢
    go_etcd_io.etcd.cache.v3.statusErrOk
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  obtain ⟨hp, hl, hIs, hG⟩ := EtcdGrove.errorString_errLeaf x
  iintro #Hm
  unfold go_etcd_io.etcd.cache.v3.statusErrOk
  iintro !> %e %he
  cases he
  isplitr
  · iexists msg
    unfold go_etcd_io.etcd.cache.v3.errorMsgIs
    iexact Hm
  isplitr
  · ipureintro; exact hl
  isplitr
  rotate_left
  · ipureintro; exact ⟨⟨EtcdGrove.ErrorStringLeaf.noFormat, EtcdGrove.errorString_errorSig⟩,
      go_etcd_io.etcd.cache.v3.stTypedErr_ptr _ hp, go_etcd_io.etcd.cache.v3.errReflOk_of_ptr _ hp⟩
  unfold go_etcd_io.etcd.cache.v3.grpcErrMethodsOk
  isplitl
  · iintro %h
    simp only [hG.1] at h; cases h
  · iintro %h
    exact absurd h hIs

/-- **An `errors.New` error is one grpc's server takes** (`srvErrOk`). -/
theorem errStr_srvErrOk [_root_.Perennial.errors.Assumptions] (x : Loc) (msg : GoString) :
    (□ ∀ Φ : val → IProp GF, ▷ Φ #msg -∗
      WP (App (Val #(methods (go.GoType.PointerType _root_.Perennial.errors.errorString.ty)
        go!"Error" #x)) (Val #())) {{ Φ }}) ⊢
    go_etcd_io.etcd.cache.v3.srvErrOk
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  iintro #Hm
  iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk
  iapply errStr_statusErrOk $$ Hm

/-- **`io.EOF`'s value is one grpc's `status` takes.** -/
theorem eof_statusErrOk [_root_.Perennial.errors.Assumptions] [_root_.Perennial.io.Assumptions]
    (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ eofIs err ⊢ go_etcd_io.etcd.cache.v3.statusErrOk err := by
  iintro ⟨#Hio, #He⟩
  ihave #Hv := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold _root_.Perennial.errors.newVar at Hv
  icases Hv with ⟨%x, #Hpt, #_, #Hmsg⟩
  iunfold eofIs at He
  icombine He Hpt gives %Heq
  subst Heq
  iapply errStr_statusErrOk $$ Hmsg

/-- **`io.EOF`'s value is one grpc's server takes.** -/
theorem eof_srvErrOk [_root_.Perennial.errors.Assumptions] [_root_.Perennial.io.Assumptions]
    (err : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ eofIs err ⊢ go_etcd_io.etcd.cache.v3.srvErrOk err := by
  iintro ⟨#Hio, #He⟩
  ihave #Hv := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold _root_.Perennial.errors.newVar at Hv
  icases Hv with ⟨%x, #Hpt, #_, #Hmsg⟩
  iunfold eofIs at He
  icombine He Hpt gives %Heq
  subst Heq
  iapply errStr_srvErrOk $$ Hmsg


end defs

end EtcdGrove
end Perennial
