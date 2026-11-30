/-
`ZeroToEnd.specAu` with the error's tree known (bootstrap restart, 2026-11-30: `ReadAll`'s error arm gives `errIsTerm`; the I/O errors' trees,
`osErrKnown`, `Proof/errors/ErrKnown.lean`). Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/ZeroToEndAuT.lean`.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.ZeroToEndAu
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
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.ZeroToEnd.specAuT : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf dq : DFrac) (d : OsFd) (m : OsMeta) (o : w64)
    (xs : List ByteG) (K : IProp GF) (P Q : OsMeta → Prop),
  0 ≤ fd.toInt → d.writable = true → m.maps = ∅ → 0 ≤ o.toInt → o.toNat ≤ m.size →
  m.size ≤ 0xffffffff000 → xs.length = m.size - o.toNat →
  P m → (∀ m' : OsMeta, m'.lo ≤ min m.lo o.toNat → m'.size ≤ m.size → P m' ∧ Q m') →
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.errors ∗
      os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
      osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own (1 : Qp).half) m ∗
      osBytes (GF := GF) d.ino o.toNat (DFrac.own (1 : Qp).half) xs ∗ K ∗
      os.truncSup (GF := GF) K d.ino o.toNat P ∗ os.truncSup (GF := GF) K d.ino m.size Q ∗
      fallocSup (GF := GF) K d.ino m.size Q }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.ZeroToEnd)) (Val #f))
  {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ osFd fd dq d ∗ K ∗
      ((⌜err = interface.nil⌝ ∗ os.ownOff f o ∗
          ∃ m' : OsMeta, ⌜m'.size = m.size ∧ m'.maps = m.maps ∧ pageEnd m.size ≤ m'.cz ∧ ZteMeta m m' ∧
            m'.lo ≤ min m.lo o.toNat⌝ ∗
            osMeta d.ino (DFrac.own (1 : Qp).half) m' ∗
            osZerosA d.ino o.toNat (m.size - o.toNat) (DFrac.own (1 : Qp).half)) ∨
       (⌜err ≠ interface.nil⌝ ∗ ∃ (o' : w64) (m' : OsMeta) (ys : List ByteG),
          ⌜o.toNat ≤ m'.size ∧ m'.maps = m.maps ∧ ys.length = m'.size - o.toNat ∧
            (ys.map Prod.fst = xs.map Prod.fst ∨ ∀ y ∈ ys, y.1 = 0)⌝ ∗
          os.ownOff f o' ∗ osMeta d.ino (DFrac.own (1 : Qp).half) m' ∗
          osBytes d.ino o.toNat (DFrac.own (1 : Qp).half) ys ∗ osErrKnown err)) }}

end spec

end EtcdGrove
end Perennial
