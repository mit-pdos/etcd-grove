/-
**The freeze law of `mvccpb.Event`'s owned objects** (#37 for grpc's #81 K-a S6, 2026-12-04, pb37-h-frz;
as `etcdserverpb/PbOwnFreeze.lean`): `eventOwnC_freeze : pbEventO.ownC l c ⊢ |={E}=> pbEventC.data.roC l c`, over
the instance's exported predicates only. `mvccpb.KeyValue` has no `PbOwned` instance (its owned form is the
decoder's `kvDecSt`, frozen by `kvDecSt_freeze`), so it has no law here. In a new module, so that `PbEvent.lean`'s
importers are not rebuilt.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMsgAllocFrac
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEvent

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section freeze
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
open Iris.ProofMode in
/-- **An owned `Event` freezes** (`PbOwned`'s `ownC` to `PbModelC`'s `roC`, any mask). -/
theorem eventOwnC_freeze (l : Loc) (c : EventC) (E : CoPset) :
    (pbEventO (GF := GF)).ownC l c ⊢ |={E}=> (pbEventC (GF := GF)).data.roC l c := by
  show eventOwnC l c ⊢ |={E}=> eventRoC l c
  unfold eventOwnC eventOwnP eventRoC eventSubs
  iintro ⟨%sc, %pk, %pp, %v, Hl, %Hv, Hk, Hp, %du, HUs⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases v with ⟨st, ty, pk', pp', us, sc'⟩
  simp only at Hv
  obtain ⟨h1, h2, h3, h4, hu0⟩ := Hv
  subst h1 h2 h3 h4
  iStructNamed Hl
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Type' with #F1
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Kv with #F2
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ PrevKv with #F3
  imod pbMsg_alloc_frac mvccpb.Event l st _ us c.uf du E
    (by show ufWire (pbSchemaOf mvccpb.Event.ty) c.uf
        rw [pbSchemaOf_event]; exact ufWire_nilSchema hu0) $$ [state sizeCache unknownFields HUs]
    with #Hpb
  · iframe
  imodintro
  isplitr
  · ipureintro; exact Hl0
  isplitl [Hk Hp]
  · iexists pk', pp'
    iframe F1 F2 F3 Hk Hp
  iframe Hpb
  ipureintro; exact hu0

end freeze

end EtcdPb
end EtcdGrove
end Perennial
