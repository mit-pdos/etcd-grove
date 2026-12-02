/-
`(*walpb.Record).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`;
#37 stage S3c): on a nil record, the typed nil itself; on a frozen record holding `c` (`recRoC`), a
fresh record, owned whole and holding exactly `c` (`recOwnC`: presence kept, `Data` a fresh non-nil
copy when present, the unknown fields copied; the size cache not copied), as an `interface{}`.
Lean-first.
-/

module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecordDec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : RecC),
  {{ (⌜l = null⌝ ∨ recRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then
        ⌜i = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l⌝
      else ∃ l' : Loc,
        ⌜i = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty) #l'⌝ ∗
        recOwnC l' c }}

end spec

end EtcdGrove
end Perennial
