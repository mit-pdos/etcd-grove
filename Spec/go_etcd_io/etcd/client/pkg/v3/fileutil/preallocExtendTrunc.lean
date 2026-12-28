/-
`fileutil.preallocExtendTrunc(f, sizeInBytes)` (preallocate.go): `Preallocate`'s fallback when
`fallocate` is not supported or interrupted: `f.Seek(0, SeekCurrent)`, `size := f.Seek(sizeInBytes,
SeekEnd)` (the end plus `sizeInBytes`, so `sizeInBytes > size` never holds), the offset sought back,
then `f.Truncate(sizeInBytes)`.

The file must be at most `sizeInBytes` long: the truncate would cut a longer file
(`nonissues/etcd-fileutil-prealloc-fallback-shrinks.md`; etcd only preallocates fresh files and
`ZeroToEnd`'s, which are no longer). Unmapped (`m.maps = ∅`: the WAL never maps its files). The
offset known, at most ext4's maximum, as the size and `sizeInBytes`.

Post: the offset unchanged, the file grown to some `w` between its size and `sizeInBytes`, all of
it on success (`preGrown`: the new bytes a zero run), and on success the zeros known from the page
cache on (`OsMeta.ZeroPg`, an `ftruncate` landed makes them) if zeros were known from at least the
size (`OsMeta.ZfGe`). Proved in
`Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/preallocExtendTrunc.lean`. Lean-first.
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
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendTrunc.spec : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd) (m : OsMeta) (o sz : w64),
  0 ≤ fd.toInt → d.writable = true → m.maps = ∅ → 0 ≤ o.toInt → o.toInt ≤ 0xffffffff000 →
  0 ≤ sz.toInt → sz.toInt ≤ 0xffffffff000 → m.size ≤ sz.toNat →
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
      osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own 1) m }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendTrunc)) (Val #f))
      (Val #sz))
  {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ os.ownOff f o ∗ osFd fd dq d ∗ errReadableOrNil err ∗
      ∃ w : Nat, ⌜m.size ≤ w ∧ w ≤ sz.toNat ∧ (err = interface.nil → w = sz.toNat)⌝ ∗
        preGrown d.ino m w (err = interface.nil ∧ m.ZfGe) }}

end spec

end EtcdGrove
end Perennial
