/-
`fileutil.preallocExtend(f, sizeInBytes)` (preallocate_unix.go): `syscall.Fallocate(fd, 0, 0,
sizeInBytes)`, a growth of the file to `sizeInBytes`; on `ENOTSUP` or `EINTR` (`errors.AsType[syscall.Errno]`,
since etcd-grove#29) the fallback `preallocExtendTrunc`.

The premises are `preallocExtendTrunc`'s (the file at most `sizeInBytes` long, unmapped, the offset
known), `sizeInBytes` positive (`Preallocate` skips 0), and `errors`' package initialized (for
`errors.As`, which the code called until etcd-grove#29; `AsType` does not need it, the premise
is kept so that the statement is unchanged). Post: the offset unchanged, the file grown to some `w` between its size and
`sizeInBytes`, all of it on success (`preGrown`: the new bytes a zero run), and on success the
zeros known from the page cache on (`OsMeta.ZeroPg`) if they were; an error only when the file system
can fail on an inode (`¬ FsNoErrIno`: a covered `fallocate` below `maxBytes` returns 0, so the fallback
is not reached either). Proved in
`Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/preallocExtend.lean`. Lean-first.
-/
module

public import Spec.errors.ErrReadable
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.Defs
public import Proof.os.Off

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
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtend.spec : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd) (m : OsMeta) (o sz : w64),
  0 ≤ fd.toInt → d.writable = true → m.maps = ∅ → 0 ≤ o.toInt → o.toInt ≤ 0xffffffff000 →
  0 < sz.toInt → sz.toInt ≤ 0xffffffff000 → m.size ≤ sz.toNat →
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.errors ∗
      os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
      osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own 1) m }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtend)) (Val #f))
      (Val #sz))
  {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ os.ownOff f o ∗ osFd fd dq d ∗ errReadableOrNil err ∗
      ∃ w : Nat, ⌜m.size ≤ w ∧ w ≤ sz.toNat ∧ (err = interface.nil → w = sz.toNat) ∧
          (err ≠ interface.nil → ¬ Fs.FsNoErrIno)⌝ ∗
        preGrown d.ino m w (err = interface.nil ∧ m.ZeroPg) }}

end spec

end EtcdGrove
end Perennial
