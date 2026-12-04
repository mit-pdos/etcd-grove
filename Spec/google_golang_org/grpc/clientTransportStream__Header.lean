/-
`s.Header()` (the grpc model's `model_transport.go`, ClientStream.Header): `waitOnHeader`, then under
`s.mu`: without a valid header (`!headerValid || noHeaders`), `nil` and the status's `Err()`; else a copy
of `header` (`metadata.MD(s.header).Copy()`) and no error.

Pre as `waitOnHeader`'s (as `TrailersOnly`'s spec), and the caller's update on the stream's meaning `E`
(`InvGrpcCliConn.lean`) at the state `σ` read: with a valid header, read access to the header map
`σ.hdr` (as `metadata.MD.Copy.spec` takes it), taken back with its `QH σ m V`, returned with the copy;
else the status `σ.st`, `nil` or one whose `Code()` is `c` (`convStatusIs`, what `closeStream`'s callers
store), and `QE σ o` (`o` the code and message, if any), returned with `Err()`'s error: `nil` for a
`nil` status or the code `OK`, else a `*status.Error` holding `σ.st` (`internal/status/status.go:125`).
Lean-first (#81 group C, row 17).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.cache.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- See the file header. -/
abbrev grpc.clientTransportStream.Header.spec : Prop :=
  ∀ (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) (E : CliSt → IProp GF)
    (I : List google_golang_org.grpc.recvMsg → IProp GF) (ci : GoInterfaceOk)
    (cd : _root_.Perennial.context.ContextDesc (IProp GF))
    (QH : CliSt → GMap GoString GoSlice → (GoString → List GoString) → IProp GF)
    (QE : CliSt → Option (w32 × GoString) → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      cliStreamH s cs Svc Pc fs κ ent γ E I ∗ cliCtxOk cs ci cd ∗ cliRstOk γ ∗
      (∀ (σ : CliSt) (e : GoInterface) (st : Loc) (c : w32) (msg : GoString),
          ⌜σ.state ≠ W32 3⌝ -∗ ⌜srvEndErr e ∧ hasGRPCStatus e⌝ -∗ statusErrOk e -∗
          ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ -∗ convStatusIs st c msg -∗ □ cd.PDone -∗
          E σ ={⊤}=∗ E (cliEndSt σ st σ.trl) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem e])) ∗
      (∀ σ, E σ ={⊤}=∗
        if σ.hv && !σ.nh then
          ∃ (m : GMap GoString GoSlice) (V : GoString → List GoString) (dq dv : DFrac),
            (⌜σ.hdr = map.nil ∧ m = ∅⌝ ∨ σ.hdr ↦${dq} m) ∗ ([∗map] k ↦ sl ∈ m, sl ↦*{dv} V k) ∗
            ((⌜σ.hdr = map.nil ∧ m = ∅⌝ ∨ σ.hdr ↦${dq} m) -∗ ([∗map] k ↦ sl ∈ m, sl ↦*{dv} V k) ={⊤}=∗
              E σ ∗ QH σ m V)
        else
          E σ ∗ ((⌜σ.st = null⌝ ∗ QE σ none) ∨
            ∃ (c : w32) (msg : GoString), convStatusIs σ.st c msg ∗ QE σ (some (c, msg)))) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"Header")) (Val #()))
  {{ (out : GoMap) (e : GoInterface), RET (PairV #out #e); ∃ σ : CliSt,
      if σ.hv && !σ.nh then
        ⌜e = interface.nil⌝ ∗
        ∃ (m m' : GMap GoString GoSlice) (V : GoString → List GoString),
          QH σ m V ∗ out ↦$ m' ∗ ⌜∀ k, (m' !! k).isSome = (m !! k).isSome⌝ ∗
          [∗map] k ↦ sl ∈ m', sl ↦* V k
      else
        ⌜out = map.nil⌝ ∗
        ((⌜σ.st = null ∧ e = interface.nil⌝ ∗ QE σ none) ∨
          ∃ (c : w32) (msg : GoString), QE σ (some (c, msg)) ∗
            (⌜c = W32 0 ∧ e = interface.nil⌝ ∨ ∃ l : Loc, ⌜c ≠ W32 0 ∧ e = interface.mkOk
                (go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) #l⌝ ∗
              l.[google_golang_org.grpc.internal.status.Error, go!"s"] ↦□ σ.st)) }}

end spec

end EtcdGrove
end Perennial
