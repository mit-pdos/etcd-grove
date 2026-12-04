/-
**What the model's eager dials need** (#81's F1, 2026-12-04; `notes/grpc-model-eager-dial.md`): since the
grpc model connects to each address its resolver reports at once, with no RPC (`ccResolverWrapper.eagerDial`,
`models/grpc/model_clientconn.go`, as grpc-go's pick_first `SubConn.Connect()`), every such address's
dialers' protocol must admit the client preface that `dialAddr` writes (`ccDialOk`), and the wrapper's
goroutines need the connection's facts (`ccrDialOk`). Lean-first (no Rocq counterpart). No axiom.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcWire
public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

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
connection at some names (`grpcConnCore`, of the wrapper's addresses `addrs`), `errMalformedFrame`'s value
(`dialAddr`'s premise: grpc's package fact does not hold it), and every address among `addrs` admitting
the client preface (`ccDialOk`). -/
def ccrDialOk (conn : Loc) (addrs : List GoString) : IProp GF :=
  iprop(∃ (γ : GrpcConnNames) (ics : List GoFunc) (dopts : List GoInterface) (Ok : IProp GF → Prop)
      (mm : GoString),
    grpcConnCore conn γ addrs ics dopts Ok ∗
    errors.newVar (GF := GF) google_golang_org.grpc.errMalformedFrame mm ∗
    [∗list] a ∈ addrs, ccDialOk a)

instance ccrDialOk_persistent (conn : Loc) (addrs : List GoString) :
    Persistent (ccrDialOk (GF := GF) conn addrs) := by
  unfold ccrDialOk; infer_instance

/-- An address among `addrs` admits the preface. -/
theorem ccDialOk_of_mem (addrs : List GoString) (a : GoString) (h : a ∈ addrs) :
    ([∗list] x ∈ addrs, ccDialOk (GF := GF) x) ⊢ ccDialOk a := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact BigSepL.bigSepL_lookup (Φ := fun _ x => ccDialOk (GF := GF) x) hi

end defs

end EtcdGrove
end Perennial
