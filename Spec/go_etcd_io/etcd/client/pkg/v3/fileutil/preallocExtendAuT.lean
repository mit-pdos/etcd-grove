/-
`preallocExtend.specAu` with the error's tree known (bootstrap restart, 2026-11-30: `ReadAll`'s error arm gives `errIsTerm`; the I/O errors' trees,
`osErrKnown`, `Proof/errors/ErrKnown.lean`). Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/preallocExtendAuT.lean`.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtendAu
public import Proof.errors.ErrKnown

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
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtend.specAuT : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd) (m : OsMeta) (o sz : w64)
    (K : IProp GF) (P : OsMeta → Prop),
  0 ≤ fd.toInt → d.writable = true → m.maps = ∅ → 0 ≤ o.toInt → o.toInt ≤ 0xffffffff000 →
  0 < sz.toInt → sz.toInt ≤ 0xffffffff000 → m.size ≤ sz.toNat → (∀ m' : OsMeta, m'.lo ≤ m.lo → m'.size ≤ sz.toNat → P m') →
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.errors ∗
      os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
      osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own (1 : Qp).half) m ∗ K ∗
      fallocSup (GF := GF) K d.ino sz.toNat P ∗ os.truncSup (GF := GF) K d.ino sz.toNat P }}
    (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.preallocExtend)) (Val #f))
      (Val #sz))
  {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ os.ownOff f o ∗ osFd fd dq d ∗ K ∗
      ∃ w : Nat, ⌜m.size ≤ w ∧ w ≤ sz.toNat ∧ (err = interface.nil → w = sz.toNat)⌝ ∗
        preGrownH d.ino m w (err = interface.nil ∧ m.ZeroPg) ∗ osErrKnown err }}

end spec

end EtcdGrove
end Perennial
