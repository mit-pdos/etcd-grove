/-
`proto.Unmarshal` into an etcd `*pb.InternalRaftRequest` (#37 IRR step 2a-ii, 2026-12-05): `pbutil.MustUnmarshalMessage`
decodes a committed normal entry's data with it (the apply package's `apply.Apply`). Lean-first; the decoded message
in its decoding state (`irrDecSt`: before the final freeze, every sub-message owned), so that the caller allocates the
invariants its own request predicates name (`apply.irrDecSt_is`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `proto.Unmarshal(d, p)` into a `*pb.InternalRaftRequest` (any value: `Unmarshal` resets it) computes the
instance's decoder `irrDecodeC` (protobuf-go's `Unmarshal` on every input, `InternalRaftRequest.PbModelUnmarshal`):
on bytes it decodes it returns `nil` and the message holds the content in its decoding state (`irrDecSt`); on any
other bytes a non-`nil` error, leaving the message some value. It never panics and never retains `d`. -/
abbrev proto.UnmarshalIRR.spec : Prop :=
  ∀ (d : GoSlice) (bs : List w8) (dq : DFrac) (p : Loc) (x : etcdserverpb.InternalRaftRequest),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ d ↦*{dq} bs ∗ p ↦ x }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #d))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty) #p)))
  {{ (err : GoInterface), RET #err; d ↦*{dq} bs ∗
      match irrDecodeC bs with
      | some c => ⌜err = interface.nil⌝ ∗ irrDecSt p c
      | none => ⌜err ≠ interface.nil⌝ ∗ ∃ x' : etcdserverpb.InternalRaftRequest, p ↦ x' }}

end spec

end EtcdGrove
end Perennial
