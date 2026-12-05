/- Lean-first (no Rocq counterpart).
# B4-R stage R5: how `hNS`'s crash arm consumes the backend row's phases (draft law, not proved)

`bkRowNext.law` states what the next start's backend image is, from each phase of the slot's backend row at a
crash (`notes/etcd-crash-b4r.md` §R5): closed (`bkImgRow` with the payload at `(D, D)` and the two credits,
`srvKeepRF`'s closed arm), open (`bkOpenRow`, `bkOpenRow_crash`) or renamed (`bkRenRow`, `bkRenRow_crash`). In
each, the next generation `L'` gets `srvCrashImageAtK`'s backend row `bkImgRow` at the file `i'` the crashed tree
names `db` and a data `D'` the payload is read at (`srvKBW_at`), which is what `hNS`'s crash arm takes as the
restart image's `D`. The name row at `L'` (`bkNameF`, an `osNames` claim on `db` with its `nameCrash`) is an input
(a wand from the crashed tree's entry): it comes from the new generation's tree (`treeLeft`), which the WAL row's crash also takes, so whoever
splits the tree for both rows supplies it (what is left for `hR`: the note's START HERE). Draft: nothing uses it.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageK

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK
open Iris Iris.BI Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The three phases of the slot's backend row: closed, opened (after the crash-mode open's commit), renamed
(after the `.recover` case's `os.Rename(<j>.snap.db, db)`). -/
inductive BkPhase where
  | closed
  | opened
  | renamed (is : Ino) (j : w64) (Ds : Data)

/-- The backend row in phase `ph` at the generation `L`, over the image's file `i0` and data `D`, payload `KB`. -/
def bkPhaseRow (L : GooseLocalGS GF) (R : Roots) (J i0 : Ino) (D : Data) (KB : Data → Data → IProp GF) :
    BkPhase → IProp GF
  | .closed => iprop(bkImgRow (hG := ⟨G, etcd_dist.atCtx L⟩) R J i0 D ∗ KB D D ∗ £ 1 ∗ £ 1)
  | .opened => bkOpenRow (hG := ⟨G, etcd_dist.atCtx L⟩) R J i0 D KB
  | .renamed is j Ds => bkRenRow (hG := ⟨G, etcd_dist.atCtx L⟩) R J i0 is j D Ds KB

/-- **The next start's backend image from each phase** (B4-R R5; the law `hNS`'s crash arm consumes, draft, not
proved): at a crash of `L` (crash premise `hQ`, bbolt's), the slot's backend row in any phase, with the slot's
payload `srvKBW`, and the next generation's name row for whatever file the crashed tree names `db` (a wand,
from the tree split), give at `L'` the restart image's backend row `bkImgRow R' J i' D'` and the payload at
`(D', D')` (the image's data `D := D'` of `srvCrashImageAtK`, `hNS`'s `.crash … D …`), the crash rest with `i'`
taken, and back the old generation's shared mode and its claim on the row's names. -/
def bkRowNext.law : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Hist) (Q : OsState → OsState → Prop),
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
  ∀ (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (R R' : Roots) (J i0 : Ino) (D : Data) (ph : BkPhase),
    ⊢ bkPhaseRow L R J i0 D (srvKBW (hG := ⟨G, etcd_dist.atCtx L⟩) γ ρo γm γf) ph -∗
      crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [] false V' -∗
      (∀ i' : Ino, ⌜V'.now.entry J go!"db" = some (.file i')⌝ -∗
        bkNameF (hG := ⟨G, etcd_dist.atCtx L'⟩) R' J i') ={⊤}=∗
      ∃ (i' : Ino) (D' : Data),
        bkImgRow (hG := ⟨G, etcd_dist.atCtx L'⟩) R' J i' D' ∗
        srvKBW (hG := ⟨G, etcd_dist.atCtx L'⟩) γ ρo γm γf D' D' ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [i'] false V' ∗
        osSharedInv (L := etcd_dist.atCtx L) R ∗
        ∃ (N : NameSet) (h : NamesH), osNames (L := etcd_dist.atCtx L) J N (DFrac.own 1) h

end law

end crashK
end EtcdGrove
end Perennial

end
