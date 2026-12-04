/-
**What the model's eager dials need** (#81's F1, 2026-12-04; `notes/grpc-model-eager-dial.md`): since the
grpc model connects to each address its resolver reports at once, with no RPC (`ccResolverWrapper.eagerDial`,
`models/grpc/model_clientconn.go`, as grpc-go's pick_first `SubConn.Connect()`), every such address's
dialers' protocol must admit the client preface that `dialAddr` writes (`ccDialOk`), and the wrapper's
goroutines need the connection's facts (`ccrDialOk`). And the one trusted law that lets a caller holding
only `grpcAddrAt a Svc` (whose dialers' protocol is the opaque `grpcCliPI Svc`) discharge it:
`grpcCliPI_preface` (an axiom), through `grpcAddrAt_dialOk`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcWire
public import Proof.google_golang_org.grpc.InvDial
import all Proof.google_golang_org.grpc.InvGrpcWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section law
variable [GooseExts] {GF : BundledGFunctors}

/-- **grpc's client protocol admits the client preface** (trust boundary, #81's F1, option (a) of its design,
approved by coordinator-E, #81 7397069790). `grpcCliPI Svc` (`InvGrpcWire.lean`) is opaque, as the S2
interface's stand-in for what grpc's transport writes on a connection to an address serving `Svc`; this law
says that writing exactly HTTP/2's client preface (`clientPrefaceBytes`) on any such connection is within it.
Justification: it is true of the intended reading `grpcCliP Svc` (`InvGrpcCallLib.lean`, whose
`grpcCliP_preface` is proved), which `grpcCliPI` is to be replaced by once `Invoke` and `Serve` are proved over
the model; and grpc-go v1.84.0's client writes exactly these 24 bytes first on every connection
(`internal/transport/http2_client.go:431`), as the model's `dialAddr` does. What it permits: any program may
write the preface (and nothing else, by this law) on a connection to a grpc address, which is what the model's
eager dial (`ccResolverWrapper.eagerDial`) writes before it closes the connection; grpc-go's server and the
model's both handle a connection that carries the preface and nothing more (it waits for a frame, then sees
the close), so `Server.Serve`'s axiom over `grpcSrvPI`/`grpcCliPI` is unaffected. -/
axiom grpcCliPI_preface (Svc : GrpcSvc GF) (cn : Nat) : ⊢ grpcCliPI Svc cn clientPrefaceBytes

end law

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The address `a` admits a gRPC client's preface** (persistent): its protocols (`addrProto`) let its
dialers write HTTP/2's client preface (`clientPrefaceBytes`) on any connection. What the model's eager
dial to `a` (`dialAddr`) writes before anything else; `grpcCliP_preface` for gRPC's client protocol. -/
def ccDialOk (a : GoString) : IProp GF :=
  iprop(∃ Pc Ps : Proto GF, addrProto (Gg := hG.goose_globalGS) a Pc Ps ∗
    □ ∀ cn, Pc cn clientPrefaceBytes)

instance ccDialOk_persistent (a : GoString) : Persistent (ccDialOk (GF := GF) a) := by
  unfold ccDialOk; infer_instance

/-- **The facts the eager dials of the connection `conn`'s resolver wrapper need** (persistent): the
connection at some names (`grpcConnCore`, of the wrapper's addresses `addrs`) and every address among
`addrs` admitting the client preface (`ccDialOk`). -/
def ccrDialOk (conn : Loc) (addrs : List GoString) : IProp GF :=
  iprop(∃ (γ : GrpcConnNames) (ics : List GoFunc) (dopts : List GoInterface) (Ok : IProp GF → Prop),
    grpcConnCore conn γ addrs ics dopts Ok ∗ [∗list] a ∈ addrs, ccDialOk a)

instance ccrDialOk_persistent (conn : Loc) (addrs : List GoString) :
    Persistent (ccrDialOk (GF := GF) conn addrs) := by
  unfold ccrDialOk; infer_instance

/-- An address among `addrs` admits the preface. -/
theorem ccDialOk_of_mem (addrs : List GoString) (a : GoString) (h : a ∈ addrs) :
    ([∗list] x ∈ addrs, ccDialOk (GF := GF) x) ⊢ ccDialOk a := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact BigSepL.bigSepL_lookup (Φ := fun _ x => ccDialOk (GF := GF) x) hi

end defs

section addrLaw
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [π : NetProtoGS] [σ : NetSlotGS]

/-- **An address serving gRPC admits the client preface** (#81's F1; permitted by the W5 owner, #84
7398071880, as a law over `InvGrpcWire`'s sealed `grpcAddrAt`, proved here through `import all` without
editing that module): its dialers' protocol is the opaque `grpcCliPI Svc`, which admits the preface by the
trusted law `grpcCliPI_preface`. **W5 must re-prove it** when the opaques `grpcCliPI`/`grpcSrvPI` are
replaced by `grpcCliP`/`grpcSrvP` (from `grpcCliP_preface` then; listed in W5's plan §6). -/
theorem grpcAddrAt_dialOk (a : GoString) (Svc : GrpcSvc GF) :
    grpcAddrAt (Gg := hG.goose_globalGS) a Svc ⊢ ccDialOk a := by
  unfold grpcAddrAt ccDialOk
  iintro ⟨#Hap, -⟩
  iexists grpcCliPI Svc, grpcSrvPI Svc
  iframe Hap
  iintro !> %cn
  iapply grpcCliPI_preface

end addrLaw

end EtcdGrove
end Perennial
