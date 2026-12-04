/-
`cc.dialAddr(addr)` (the grpc model's `model_clientconn.go`): one connection attempt to the address
`addr` of the connection `cc` (`grpcConnCore`, `InvDial.lean`; `addr` one of its addresses,
`grpcAddrIn`), whose protocols are `Pc` (what dialers write) and `Ps` (what acceptors write,
`addrProto`): it dials `addr.Addr` (`net.DialTimeout`, the dial facts' default dialer), handshakes
with the insecure credentials, writes the client's preface (`clientPrefaceBytes`, which `Pc` allows:
`grpcCliP_preface` for `grpcCliP`) and reads one byte, the server's preface (`settingsBytes`), under
the connect deadline. It returns

* the connection (`net.isConn c cn false addr.Addr`: the dialer's end), the insecure auth info and
  `nil`, with the end's tokens: new (`connFresh`), written the preface (`sendTok`), read the server's
  preface (`recvTokL`: its protocol fact one step later, as a `Read` gives it) and the read deadline's
  token (`rdlTok`, at whatever the last `SetReadDeadline` left);
* or `nil`, `nil` and a `connectionError` (`srvWriteErr`), the connection (if any) closed.

`errMalformedFrame`'s value (`errors.newVar`, the `Error()` of the failure "error reading server
preface: grpc: malformed frame") is a premise: grpc's package fact (`grpcInit`) does not hold it yet.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcDialAddr
public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.google_golang_org.grpc.InvDial
public import Spec.google_golang_org.grpc.credentials.insecure.insecureTC__ClientHandshake

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev grpc.ClientConn.dialAddr.spec : Prop :=
  ∀ (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) (addr : google_golang_org.grpc.resolver.Address)
    (Pc Ps : Proto GF) (mm : GoString),
  {{ grpcConnCore conn γ addrs ics dopts Ok ∗ ⌜grpcAddrIn addrs addr⌝ ∗
      addrProto (Gg := hG.goose_globalGS) addr.Addr' Pc Ps ∗ (□ ∀ cn, Pc cn clientPrefaceBytes) ∗
      errors.newVar (GF := GF) google_golang_org.grpc.errMalformedFrame mm }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"dialAddr"))
      (Val #addr))
  {{ (c : GoInterface) (ai : GoInterface) (err : GoInterface), RET (PairV (PairV #c #ai) #err);
      (⌜err = interface.nil ∧ ai = insecure.insecureAuthInfo⌝ ∗
        ∃ cn, net.isConn (GF := GF) c cn false addr.Addr' ∗
          connFresh (Gg := hG.goose_globalGS) cn false ∗
          sendTok (Gg := hG.goose_globalGS) cn false Pc clientPrefaceBytes ∗
          recvTokL (Gg := hG.goose_globalGS) cn false Ps settingsBytes ∗
          ∃ b, rdlTok (Gg := hG.goose_globalGS) cn false b) ∨
      ⌜c = interface.nil ∧ ai = interface.nil ∧ srvWriteErr err⌝ }}

end spec

end EtcdGrove
end Perennial
