/-
`s.Trailer()` (the grpc model's `model_transport.go`, Stream.Trailer): a copy of `trailer`, read under
`s.mu` (`metadata.MD(s.trailer).Copy()`). What the state means is the stream's (`E`, `cliStateMu`,
`InvGrpcCliConn.lean`), so the caller gives, at the state `σ` read, read access to the trailer map
`σ.trl` (`nil` with no entries, or a map at some fraction, each value a slice of strings `V k`), as
`metadata.MD.Copy.spec` takes it, and takes it back with its `Q σ m V`, which is returned with the copy.
Lean-first (#81 group C, row 17).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.clientTransportStream.Trailer.spec : Prop :=
  ∀ (s : Loc) (E : CliSt → IProp GF)
    (Q : CliSt → GMap GoString GoSlice → (GoString → List GoString) → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ cliStateMu s E ∗
      (∀ σ, E σ ={⊤}=∗ ∃ (m : GMap GoString GoSlice) (V : GoString → List GoString) (dq dv : DFrac),
        (⌜σ.trl = map.nil ∧ m = ∅⌝ ∨ σ.trl ↦${dq} m) ∗ ([∗map] k ↦ sl ∈ m, sl ↦*{dv} V k) ∗
        ((⌜σ.trl = map.nil ∧ m = ∅⌝ ∨ σ.trl ↦${dq} m) -∗ ([∗map] k ↦ sl ∈ m, sl ↦*{dv} V k) ={⊤}=∗
          E σ ∗ Q σ m V)) }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!!
      go!"Trailer")) (Val #()))
  {{ (out : GoMap), RET #out; ∃ (σ : CliSt) (m m' : GMap GoString GoSlice) (V : GoString → List GoString),
      Q σ m V ∗ out ↦$ m' ∗ ⌜∀ k, (m' !! k).isSome = (m !! k).isSome⌝ ∗
      [∗map] k ↦ sl ∈ m', sl ↦* V k }}

end spec

end EtcdGrove
end Perennial
