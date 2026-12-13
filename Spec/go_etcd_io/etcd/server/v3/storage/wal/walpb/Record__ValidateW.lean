/-
`rec.Validate(crc)` (record.go:26-31, translated), a second spec: as `Record.Validate.spec`, its error the
`*fmt.wrapError` of `ErrCRCMismatch` (`fmt.wrapsTo`), from which the decoder builds its trees at both `io.EOF`
and `io.ErrUnexpectedEOF` (F12 (D1), 2026-12-10; ledger, "the WAL reader's soft-stop hole"). Over
`fmt.ErrorfWraps.spec`. Proved in `Proof/go_etcd_io/etcd/server/v3/storage/wal/walpb/Record__ValidateW.lean`.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.Defs
public import Spec.fmt.ErrorfWraps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc WalFs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.Validate.specW : Prop :=
  ∀ (l : Loc) (r : WalRec) (crc : w32) (e : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
      globalAddr go_etcd_io.etcd.server.v3.storage.wal.walpb.ErrCRCMismatch ↦□ GoInterface.ok e ∗
      errOk e ∗ ownRec l r }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty @!! go!"Validate")) (Val #crc))
  {{ (err : GoInterface), RET #err; ownRec l r ∗
      (⌜err = GoInterface.nil ∧ r.crc = crc⌝ ∨
       ⌜r.crc ≠ crc⌝ ∗ ∃ ei : GoInterfaceOk, ⌜err = GoInterface.ok ei⌝ ∗ errOk ei ∗
         fmt.wrapsTo ei (GoInterface.ok e)) }}

end spec

end EtcdGrove
end Perennial
