/-
`proto.Marshal` of an owned message, over the marshal laws only (2026-12-12, pinsnap; ledger 2026-12-12,
"`wal.WAL.SaveSnapshot.specOwned` ... G8"): `proto.MarshalPbOwned.spec` with `PbOwnedOk I O` weakened to
`PbOwnedMarshalOk I O` (`PbOwned.lean`: the five conjuncts the marshal uses, not the decoded-object law), so
that an instance whose `ownC` pins a sub-message's pointer (`walpb`'s `pbSnapOAt`) can be marshalled.
`MarshalPbOwned.spec` is this at `PbOwnedOk.marshalOk`. Proved in
`Proof/google_golang_org/protobuf/proto/MarshalPbOwnedM.lean`. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbOwned

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`proto.Marshal(m)` of an owned `*T`**, as `proto.MarshalPbOwned.spec` (its docstring: the size caches,
the premises), with `PbOwnedMarshalOk I O` for `PbOwnedOk I O`. -/
abbrev proto.MarshalPbOwnedM.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (O : PbOwned I), PbOwnedMarshalOk I O →
  ∀ (l : Loc) (c : I.data.C), I.data.marshals (I.data.modelOf c) → I.data.size c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ O.ownC l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      O.ownCFresh l c ∗
      d ↦* pbEncC I c ∗ ownSliceCap w8 d (DFrac.own 1) ∗ ⌜l ≠ null → d ≠ slice.nil⌝ }}

end spec

end EtcdGrove
end Perennial
