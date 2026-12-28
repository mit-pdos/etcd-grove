/-
**The right to listen at an address that serves gRPC, with the protocols named** (real start-up, 2026-12-25; Lean-first, no Rocq counterpart).
Beside `InvGrpcDialOk.lean`, the dialer's side: `grpcAddrAt` is sealed (`InvGrpcWire.lean`), so its law is proved here, inside grpc's modules.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcWire
public import Proof.net.ListenerOk
import all Proof.google_golang_org.grpc.InvGrpcWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σ : NetSlotGS]

/-- (2026-12-25, approved, #102 8088818225; a theorem, no new trust; review `notes/axiom-review/grpc-clipi-preface.md`, last section)
**An address that serves `Svc` may be listened at, by grpc's own protocols for `Svc`** (`lisAddrProto`, what
`transport.NewListenerWithOpts` and the contract of its listener take). `grpc.Server.Serve` asks of a listener that is not `net.Listen`'s own that
its connections follow `grpcCliPI Svc` and `grpcSrvPI Svc` (`grpcServeTokLis`), so the names are needed; `grpcAddrAt_proto` hides them.
What it adds to `grpcAddrAt_dialOk` and `grpcAddrAt_proto`: only the names. They give no right to write: the laws of `grpcCliPI` are `grpcCliPI_preface`
(a prefix of the preface may be written) and `grpcCliPI_first` (which gives a fact, no right), and `grpcSrvPI` has none, so a listener of any program but
grpc's can write nothing. A program that accepts here learns from `grpcCliPI_first` that what it reads is a prefix of the preface or starts with it, so a Go program that
panics on other first bytes has a proof, and is safe only because that axiom is true.
When `grpcCliPI`/`grpcSrvPI` are replaced by the defined `grpcCliP`/`grpcSrvP`, whoever holds `grpcAddrAt` will hold those by name: their bodies must
stay sealed (`@[no_expose]`, `InvGrpcCallLib.lean`), or C1, C2 and C2' of `notes/axiom-review/s2-interface.md` come back. -/
theorem grpcAddrAt_lisAddrProto (a : GoString) (Svc : GrpcSvc GF) :
    grpcAddrAt (Gg := hG.goose_globalGS) a Svc ⊢ lisAddrProto a (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc) := by
  unfold grpcAddrAt
  iintro ⟨#Hp, -⟩
  iapply lisAddrProto_of_addrProto
  iexact Hp

end EtcdGrove
end Perennial
