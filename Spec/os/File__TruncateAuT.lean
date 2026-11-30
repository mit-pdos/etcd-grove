/-
`os.File.Truncate.specAu` (`File__TruncateAu.lean`) with the error's tree known (`osErrKnown err`,
`Proof/errors/ErrKnown.lean`: `nil` or a `*PathError` of the failing errno), for `ZeroToEnd.specAuT`
(bootstrap restart, 2026-11-30: `ReadAll`'s error arm gives `errIsTerm`). Proved in
`Proof/os/File__TruncateAu.lean` (`wp_proofAuT`; `wp_proofAu` is its corollary). Lean-first.
-/
module

public import Spec.os.File__TruncateAu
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
variable [os.Assumptions]

/-- See the file header. -/
abbrev os.File.Truncate.specAuT : Prop :=
  ∀ (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sz : w64) (dq : DFrac) (d : OsFd)
    (m : OsMeta) (xs : List ByteG) (K : IProp GF) (P : OsMeta → Prop),
  0 ≤ fd.toInt → d.writable = true → 0 ≤ sz.toInt → m.maps = ∅ → xs.length = m.size - sz.toNat →
  P m → (∀ m' : OsMeta, m'.lo ≤ min m.lo sz.toNat → m'.size = m.size ∨ m'.size = sz.toNat → P m') →
  {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ osFd (GF := GF) fd dq d ∗
      osMeta (GF := GF) d.ino (DFrac.own (1 : Qp).half) m ∗
      osBytes (GF := GF) d.ino (min m.size sz.toNat) (DFrac.own (1 : Qp).half) xs ∗
      K ∗ os.truncSup (GF := GF) K d.ino sz.toNat P }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Truncate")) (Val #sz))
  {{ (err : GoInterface), RET #err; os.ownFile f fd name dqf ∗ osFd fd dq d ∗ K ∗
      ((⌜err = interface.nil⌝ ∗ ∃ zs, os.ftDoneH d.ino m sz.toNat zs) ∨
       (⌜err ≠ interface.nil ∧ (¬ FsNoErrIno ∨ maxBytes < sz.toNat)⌝ ∗
         ((∃ zs, os.ftDoneH d.ino m sz.toNat zs) ∨
          ∃ xs' : List ByteG, ⌜xs'.map Prod.fst = xs.map Prod.fst⌝ ∗
            os.ftUndoneH d.ino m sz.toNat xs'))) ∗
      fmtErrorOkOrNil err ∗ osErrKnown err }}

end spec

end EtcdGrove
end Perennial
