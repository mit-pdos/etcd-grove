/- Lean-first (no Rocq counterpart).
# B4-R stage R5: how `hNS`'s crash arm consumes the backend row's phases (`bkRowNext.law`, proved: `bkRowNext_law_holds`)

`bkRowNext.law` states what the next start's backend image is, from each phase of the slot's backend row at a
crash (`notes/etcd-crash-b4r.md` §R5): closed (`bkImgRow` with the payload at `(D, D)` and the two credits,
`srvKeepRF`'s closed arm), open (`bkOpenRow`, `bkOpenRow_crash`) or renamed (`bkRenRow`, `bkRenRow_crash`). In
each, the next generation `L'` gets `srvCrashImageAtK`'s backend row `bkImgRow` at the file `i'` the crashed tree
names `db` and a data `D'` the payload is read at (`srvKBW_at`), which is what `hNS`'s crash arm takes as the
restart image's `D`. The name row at `L'` (`bkNameF`, an `osNames` claim on `db` with its `nameCrash`) is an input
(a wand from the crashed tree's entry): it comes from the new generation's tree (`treeLeft`), which the WAL row's crash also takes, so whoever
splits the tree for both rows supplies it (what is left for `hR`: the note's START HERE). Nothing uses it yet.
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
  | .renamed is j Ds => bkRenRow (hG := ⟨G, etcd_dist.atCtx L⟩) R J i0 is j Ds KB

/-- **The next start's backend image from each phase** (B4-R R5; the law `hNS`'s crash arm consumes; proved by
`bkRowNext_law_holds`): at a crash of `L` (crash premise `hQ`, bbolt's), the slot's backend row in any phase, with the slot's
payload `srvKBW`, and the next generation's name row for whatever file the crashed tree names `db` (a wand,
from the tree split), give at `L'` the restart image's backend row `bkImgRow R' J i' D'` and the payload at
`(D', D')` (the image's data `D := D'` of `srvCrashImageAtK`, `hNS`'s `.crash … D …`), the crash rest with `i'`
taken, and back the old generation's shared mode and its claim on the row's names, at any fraction ((F), 2026-12-05,
etcd-grove-03 #50 7437431476: the rows keep a fraction from `.open0` on; until then the whole claim). -/
def bkRowNext.law : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Hist) (Q : OsState → OsState → Prop),
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
  ∀ (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (R R' : Roots) (J i0 : Ino) (D : Data) (ph : BkPhase)
    (tt : Bool) (Dx : List Ino), (∀ i, V'.now.entry J go!"db" = some (.file i) → i ∉ Dx) →
    ⊢ bkPhaseRow L R J i0 D (srvKBW (hG := ⟨G, etcd_dist.atCtx L⟩) γ ρo γm γf) ph -∗
      crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dx tt V' -∗
      (∀ i' : Ino, ⌜V'.now.entry J go!"db" = some (.file i')⌝ -∗
        bkNameF (hG := ⟨G, etcd_dist.atCtx L'⟩) R' J i') ={⊤}=∗
      ∃ (i' : Ino) (D' : Data),
        bkImgRow (hG := ⟨G, etcd_dist.atCtx L'⟩) R' J i' D' ∗
        srvKBW (hG := ⟨G, etcd_dist.atCtx L'⟩) γ ρo γm γf D' D' ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) (i' :: Dx) tt V' ∗
        osSharedInv (L := etcd_dist.atCtx L) R ∗
        ∃ (N : NameSet) (dq : DFrac) (h : NamesH), osNames (L := etcd_dist.atCtx L) J N dq h

/-- `bkImgAny` is ghost state only: the same at every generation (mvcc's sealed image by `mvccImage_gen`,
the rest by its global instances). -/
theorem bkImgAny_ctx (L1 L2 : GooseLocalGS GF) (γ : SrvRaft) (ρo : ReqNames) (D : Data) :
    bkImgAny (GF := GF) (hG := ⟨G, etcd_dist.atCtx L1⟩) γ ρo D ⊢
      bkImgAny (GF := GF) (hG := ⟨G, etcd_dist.atCtx L2⟩) γ ρo D := by
  unfold bkImgAny bkImg
  exact exists_mono fun _ => exists_mono fun _ => exists_mono fun _ =>
    sep_mono .rfl <| sep_mono .rfl <|
      sep_mono (exists_mono fun _ => (mvcc.api.mvccImage_gen G L1 L2 ..).1) .rfl

/-- `srvKBW` is ghost state only: the same at every generation's local state. -/
theorem srvKBW_ctx (L1 L2 : GooseLocalGS GF) (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (Dl Dn : Data) :
    srvKBW (GF := GF) (hG := ⟨G, etcd_dist.atCtx L1⟩) γ ρo γm γf Dl Dn ⊢
      srvKBW (GF := GF) (hG := ⟨G, etcd_dist.atCtx L2⟩) γ ρo γm γf Dl Dn := by
  unfold srvKBW bkPayload
  exact sep_mono (sep_mono (intuitionistically_mono (bkImgAny_ctx L1 L2 γ ρo Dl))
    (intuitionistically_mono (bkImgAny_ctx L1 L2 γ ρo Dn))) .rfl

/-- **`bkRowNext.law` holds** (B4-R R5, B4R-10): the closed phase by the name's crash promise (`nameCrash_crash`)
and the settled file's crash (`fileHoldsMDurC_crash`), the open phase by `bkOpenRow_crash`, the renamed by
`bkRenRow_crash`; the payload read at the data the crash left (`srvKBW_at`). -/
theorem bkRowNext_law_holds : bkRowNext.law (GF := GF) := by
  unfold bkRowNext.law
  intro L L' V' Q hQ γ ρo γm γf R R' J i0 D ph tt Dx hDx
  cases ph with
  | closed =>
    simp only [bkPhaseRow]
    iintro ⟨Hrow, HK, -, -⟩ - Hrest Hnm
    iunfold bkImgRow at Hrow
    icases Hrow with ⟨%hfs, Hf0, Hdn⟩
    obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
    have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
    subst hSc
    have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
    isimp only [backend.onFs_some hfs', bkNameF] at Hf0 Hdn
    icases Hdn with ⟨#Hsh, %h, Hn, #Hnc⟩
    imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' R J go!"db" (DFrac.own 1) h
        (durNamed i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, Hn⟩
    unfold durNamed at hdb
    icases bbolt.fileHoldsMDurC_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' i0 (hDx _ hdb)
        ⟨J, go!"db", hdb⟩ D $$ Hrest Hf0 with ⟨Hf', Hrest⟩
    ispecialize Hnm $$ %i0 %hdb
    imodintro
    iexists i0, D
    isplitl [Hf' Hnm]
    · iunfold bkImgRow
      isimp only [backend.onFs_some hfs']
      isplitr
      · ipureintro; exact ⟨_, hfs'⟩
      isplitl [Hf']
      · iexact Hf'
      iexact Hnm
    isplitl [HK]
    · iapply (srvKBW_ctx L L' γ ρo γm γf D D)
      iexact HK
    iframe Hrest Hsh
    iexists _, _, h; iexact Hn
  | opened =>
    simp only [bkPhaseRow]
    iintro Hrow #Hcr Hrest Hnm
    iunfold bkOpenRow at Hrow
    icases Hrow with ⟨%hfs, Hr2⟩
    imod bkOpenRow_crash L L' V' Q hQ R J i0 D _ Dx hDx $$ [Hr2] Hcr Hrest
      with ⟨%hdb, ⟨%D', %Dl, %Dn, %hD', Hf', HK⟩, Hrest, #Hsh, %dq, %h, Hn⟩
    · iunfold bkOpenRow
      isplitr
      · ipureintro; exact hfs
      iexact Hr2
    ihave HK := srvKBW_at (hG := ⟨G, etcd_dist.atCtx L⟩) γ ρo γm γf Dl Dn D' hD' $$ HK
    -- (#88 B7) a crash in `init` leaves the empty data, which no image is (`bkImgAny_not_fresh`)
    unfold bbolt.fileHoldsMDurCI
    icases Hf' with (Hf' | ⟨%h0, -⟩)
    rotate_left
    · iexfalso
      unfold srvKBW bkPayload
      icases HK with ⟨⟨#Hi, -⟩, -⟩
      iapply bkImgAny_not_fresh (hG := ⟨G, etcd_dist.atCtx L⟩) γ ρo D' (Or.inl h0) $$ Hi
    obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
    have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
    subst hSc
    have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
    ispecialize Hnm $$ %i0 %hdb
    imodintro
    iexists i0, D'
    isplitl [Hf' Hnm]
    · iunfold bkImgRow
      isimp only [backend.onFs_some hfs']
      isplitr
      · ipureintro; exact ⟨_, hfs'⟩
      isplitl [Hf']
      · iexact Hf'
      iexact Hnm
    isplitl [HK]
    · iapply (srvKBW_ctx L L' γ ρo γm γf D' D')
      iexact HK
    iframe Hrest Hsh
    iexists _, _, h; iexact Hn
  | renamed is j Ds =>
    simp only [bkPhaseRow]
    iintro Hrow - Hrest Hnm
    iunfold bkRenRow at Hrow
    icases Hrow with ⟨%hfs, Hr2⟩
    imod bkRenRow_crash L L' V' Q R J i0 is j Ds _ Dx hDx $$ [Hr2] Hrest
      with ⟨%i', %D', %Dl, %Dn, %hp, Hf', HK, Hrest, #Hsh, %dq, %h, Hn⟩
    · iunfold bkRenRow
      isplitr
      · ipureintro; exact hfs
      iexact Hr2
    obtain ⟨hdb, -, hD'⟩ := hp
    obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
    have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
    subst hSc
    have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
    ispecialize Hnm $$ %i' %hdb
    imodintro
    iexists i', D'
    isplitl [Hf' Hnm]
    · iunfold bkImgRow
      isimp only [backend.onFs_some hfs']
      isplitr
      · ipureintro; exact ⟨_, hfs'⟩
      isplitl [Hf']
      · iexact Hf'
      iexact Hnm
    isplitl [HK]
    · iapply (srvKBW_ctx L L' γ ρo γm γf D' D')
      iapply (srvKBW_at (hG := ⟨G, etcd_dist.atCtx L⟩) γ ρo γm γf Dl Dn D' hD')
      iexact HK
    iframe Hrest Hsh
    iexists _, _, h; iexact Hn

end law

end crashK
end EtcdGrove
end Perennial

end
