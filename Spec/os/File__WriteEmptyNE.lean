/- Lean-first (no Rocq counterpart).

**`f.Write(b)` of an empty `b` on a writable fd, with no error**: `(0, nil)`, nothing changed. What Go does:
`poll.FD.Write` issues a zero-byte `write(2)`, which on Linux answers 0 on an fd open for writing
(measured on configuration C: `examples/osfs/semantics/model_os_writefile.go`, `TestEmptyWrite`: `(0, nil)`
on a writable fd, `EBADF` only on a read-only one). What `fileutil.IsDirWriteable`'s probe
(`os.WriteFile(dir/.touch, []byte(""), 0600)`, opened `O_WRONLY|O_CREATE|O_TRUNC`) needs for
`fileutil.CreateDirAll.specNE`.

**Unproved: a hypothesis** (no `wp_proof`; the WAL's `Link` takes it as one) until the trusted model's empty
write is fixed (#92 7629824180): `models/os/model.go`'s `(*File).Write` returns, for an empty `b`, any errno
(`gomodel.ChooseUint64`) without a step of the file extension, so `FsNoErr` (`NoIoErr`) cannot exclude it
and this spec is not provable over the current model (`os.File.Write.wp_emptyK`). The proposed fix routes
the empty write through the extension's `pwrite`, which `NoIoErr` covers ("a failing `pwrite` ... with no
data"); the premise `FsNoErr` is the one that proof will need. Statement as Go behaves; do not weaken it.
-/
module

public import Proof.os.Base
public import Proof.os.Off
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.File.Write.specEmptyNE : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (dqs : DFrac) (o : w64)
    (dqd : DFrac) (d : OsFd),
  FsNoErr → d.writable = true → 0 ≤ fd.toInt →
  {{ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗ sl ↦*{dqs} ([] : List w8) ∗
      osFd (GF := GF) fd dqd d }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
  {{ RET (PairV #(W64 0) #interface.nil); os.ownFile f fd name dqf ∗ os.ownOff f o ∗
      sl ↦*{dqs} ([] : List w8) ∗ osFd fd dqd d }}

end spec

end EtcdGrove
end Perennial
