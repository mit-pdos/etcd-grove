/- Lean-first (no Rocq counterpart).

`fileWriter{f}.Write(p)` (W3e): `f.Write(p)`, nothing else: whatever `(*os.File).Write` guarantees, it
guarantees (the triple of the call on the field, any postcondition `Φ`). `server.snapshot` gives
`tx.WriteTo` the writer `fileWriter{f}` (its only method is `Write`, so `io.writerPlain` holds of it and
`io.Copy` writes by `Write` alone) and builds `io.writerOk` from this spec and the `os` writer stream
(`Proof/os/WriterStream.lean`, `os.File.writerStream`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net
open bbolt (Data BktData BoltEnt bktEnts)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev fileWriter.Write.spec : Prop :=
  ∀ (w : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.fileWriter) (p : GoSlice)
    (Φ : w64 → GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      WP (App (Val (w.f' @!! go.GoType.PointerType _root_.Perennial.os.File.ty @!! go!"Write")) (Val #p))
        {{ v, ∃ (n : w64) (err : GoInterface), ⌜v = PairV #n #err⌝ ∗ Φ n err }} }}
    (App (Val (w @!! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.fileWriter.ty @!! go!"Write"))
      (Val #p))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err); Φ n err }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
