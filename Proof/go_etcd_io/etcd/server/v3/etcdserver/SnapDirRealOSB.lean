/- Lean-first (no Rocq counterpart).

**Real `storage.OpenSnapshotBackend` caller wired over `snapEntry.snapDirInvBEL` (`snapDirE_take_lend`)
and born-store `DataBorn` at-rest/live bridge (`snapDirRawE`, `snapDirKeepEL`)**
(I-S, I-B, D63, D64, D80; v6/v6.1 snapshot track, #92 7659949689, 7660073931).

Side module (0 existing specs edited, 0 TCB rows moved):
1. **`openSnapshotBackend_from_snapDirInvBEL_lend`** (D63 real caller):
   - Takes `<md.Index'>.snap.db` from `snapDirInvBEL` via `snapDirE_take_lend` (automatically running
     `Fs.osNames_histCoh`, recovering exact `backend.durNamed x` via `snapEntrySCard`, and sealing
     code's half claim into `storage.snapHeldQ` via `storage.snapHeld_intro` + `storage.snapHeld_lend`).
   - Calls the **REAL, UNCHANGED `storage.OpenSnapshotBackend.spec`** directly!
   - Handles **both** outcomes:
     - **Success (`err = nil`)**: returns the new open backend (`newPostKM`, `hooksAt`, `openOutM`, `bFile`,
       `renamedDur`, `R'`, `Q D`, `□ img md.Index' D`) plus the store's lend record ready for `daRenDone`
       + `bornFloor_renDone`;
     - **Error (`err ≠ nil`)**: returns `storage.snapHeldQ` + `bPathQ` + the store's lend half intact
       (with no lost file or claim; raw body rollback/drop live in `snapDirBodyEL_putBack` / `snapDirBodyEL_drop_taken`).
2. **`snapDirRawM_to_snapDirRawE`** (`DataBorn` at-rest bridge):
   - Unconditionally embeds `snapCrash.snapDirRawM` (old `M`/`F` split) into `snapEntry.snapDirRawE`
     (`dirR ∗ snapTouchOwn ∗ snapDirBodyE iprop(emp) (rootsIs R)`), so `DataBorn`'s at-rest `RestDB` arms
     migrate cleanly to `snapDirBodyE`.
3. **`dataRunBE_crash`** (`DataBorn` live `.run` crash over `snapDirKeepEL` + `rmRunB0`):
   - Crashes a live `snapDirKeepEL ... (rmRunB0 γf γrm WLb)` directory directly into settled
     `snapDirBodyE iprop(emp) (rootsIs R)` at `L'` via `snapDirKeepEL_crash`, preserving D62–D64 and D80.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirKeepEL
public import Spec.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend
import all Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRaw

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapEntry

open Iris Iris.BI Iris.ProofMode Fs backend storage snapCrash go_etcd_io.raft.v3

/-! ### Part 1: Real `storage.OpenSnapshotBackend` caller wired over `snapDirInvBEL` (`snapDirE_take_lend`) -/

section osbCaller
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **Store-side half claim + durable file record held across `OpenSnapshotBackend` (from `snapDirE_take_lend`)**
(I-S, D63): matches `DataLive.lean`'s `dataLend` shape without touching `robust/`. -/
def snapLendRec (sd : GoString) (img : w64 → Data → IProp GF) (k : w64) (js x : Ino) (D : Data) : IProp GF :=
  iprop(∃ (R0 : Roots) (h : NamesH),
    ⌜h.cur !! snap.snapDBName k = some (.file x)⌝ ∗
    osSharedInv R0 ∗ osPathS R0 sd DFrac.discard js ∗
    osNames js (.only [snap.snapDBName k]) (DFrac.own (1 : Qp).half) h ∗
    nameCrash h js (snap.snapDBName k) (backend.durNamed x) ∗
    fileHoldsMDurS x D ∗ □ img k D)

/-- **D63 Real `storage.OpenSnapshotBackend` caller wired over `snapDirInvBEL`** (I-S, D63):
1. Atomically takes `<md.Index'>.snap.db` from `snapDirInvBEL` via `snapDirE_take_lend` under `£ 1`
   and `notCrashed` (refuting `Rm md.Index'` and sealing code's half into `storage.snapHeldQ`).
2. Calls the **REAL, UNCHANGED `storage.OpenSnapshotBackend.spec`** directly with `c1 = (1 : Qp).half`,
   `s1 = some (1 : Qp).half`, `F := fun i' => ⌜i' = x⌝`!
3. Returns either the opened new backend (`err = nil`) or the untouched `snapHeldQ ∗ bPathQ ∗ snapLendRec`
   (`err ≠ nil`), preserving both crash safety and zero-TCB-move compatibility. -/
theorem openSnapshotBackend_from_snapDirInvBEL_lend [nec : FsNoErrAll]
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (wp_OSB : storage.OpenSnapshotBackend.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (ss sn mp hk : Loc) (dq dq' : DFrac)
    (md : SnapshotMetadataM) (o : Option SnapMetaC) (P : BParams) (W Pk K : BNames → IProp GF)
    (γd : GName) (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    (γo : DBNames) (R R' : IProp GF) (Q : Data → IProp GF)
    (c2 : Qp) (s2 : Option Qp) (J : Ino)
    (bm : Ino → BModeF HasLC.hasLC GF) (Qc Qo : Option (Nat × Nat × Ino) × Ino → IProp GF)
    (Qr : Ino → IProp GF)
    (hdd : cfg.DataDir'.length < 2 ^ 60)
    (hmo : (o.map SnapMetaC.model).getD metaZero = md)
    (hc2 : fracRest c2 s2) :
    {{ £ 1 ∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
        snapDirInvBEL (config.snapDirOf cfg.DataDir') γd img Rm ∗
        snapSaved γd md.Index' ∗
        R ∗ (R -∗ Rm md.Index' -∗ False) ∗
        (∀ D : Data, R -∗ □ img md.Index' D ==∗ R' ∗ Q D ∗ □ Rm md.Index') ∗
        bPathQ γo (config.backendPathOf cfg.DataDir') c2 J ∗
        (∀ D : Data, □ img md.Index' D -∗ ∀ is : Ino,
          openPre cfg (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
            P D W Pk K (bm is)) ∗
        (∀ (D : Data) (js x : Ino),
          Q D -∗ snapLendRec (config.snapDirOf cfg.DataDir') img md.Index' js x D -∗
          (⌜js = J⌝ -∗ renStep (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
            (config.backendPathOf cfg.DataDir') γo (some (1 : Qp).half) s2 J (fun i' => iprop(⌜i' = x⌝)) Qr) ∗
          (∀ is : Ino, fileAtID (config.backendPathOf cfg.DataDir') c2 is J Qr -∗
            renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
              (config.backendPathOf cfg.DataDir') -∗
            newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D Qc Qo P W Pk (bm is))) }}
      (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackend)) (Val #cfg))
        (Val #ss)) (Val #sn)) (Val #hk))
    {{ (be err : GoInterface), RET (PairV #be #err);
        notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        sn.[raftpb.Snapshot, go!"Metadata"] ↦{dq} mp ∗ smOptCC mp dq' o ∗
        ∃ (D : Data) (js x : Ino), □ img md.Index' D ∗
          ((⌜err = GoInterface.nil⌝ ∗ ∃ (is : Ino) (b : Loc) (γ : BNames) (i0 : Ino),
              ⌜be = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b⌝ ∗
              newPostKM γ P W Pk K b D ((bm is).at i0).tagOf ∗
              hooksAt b (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk) ∗
              openOutM (config.backendPathOf cfg.DataDir') γ P W Pk cfg.UnsafeNoFsync' Qo i0 (bm is) ∗ R' ∗
              bFile γ (config.backendPathOf cfg.DataDir') ∗
              renamedDur (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                (config.backendPathOf cfg.DataDir')) ∨
           (⌜err ≠ GoInterface.nil ∧ be = GoInterface.nil ∧
              ¬ (snap.dirReadOk ss ∧
                renameOk (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index')
                  (config.backendPathOf cfg.DataDir'))⌝ ∗
              snapHeldQ (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (1 : Qp).half js
                (fun i' => iprop(⌜i' = x⌝)) R' ∗
              bPathQ γo (config.backendPathOf cfg.DataDir') c2 J)) }} := by
  iintro %Φ ⟨Hlc, Hnc, #Hpkg, #Hss, HM, Hsm, #Hinv, #Hsav, HR, Hno, Hup, Hbp, Hop, Hren⟩ HΦ
  have hSh : (↑osShN : CoPset) ⊆ (⊤ : CoPset) \ ↑snapDirN := by
    have h : (↑snapDirN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h p ⟨hn, hp⟩⟩
  iapply wp_fupd
  imod (snapDirE_take_lend (⊤ : CoPset) CoPset.subseteq_top hSh
      (config.snapDirOf cfg.DataDir') γd img Rm md.Index' R R' Q)
    $$ Hlc Hinv Hsav HR Hno Hup Hnc
    with ⟨Hnc, %D, %js, %x, HQ, #Himg, Hheld, ⟨%R0, %h, %hcur, #Hsi, #Hp, Hnm, #Hnc0, Hfx⟩⟩
  ihave HopD := Hop $$ %D Himg
  ihave Hlend : snapLendRec (config.snapDirOf cfg.DataDir') img md.Index' js x D $$ [Hnm Hfx]
  · iunfold snapLendRec
    iexists R0, h
    iframe Hsi Hp Hnm Hnc0 Hfx Himg
    ipureintro; exact hcur
  icases Hren $$ %D %js %x HQ Hlend with ⟨Hstep, Hnf⟩
  have hc1 : fracRest (1 : Qp).half (some (1 : Qp).half) := Qp.half_add_half 1
  wp_apply (wp_OSB cfg ss sn mp hk dq dq' md o P D W Pk K γo R'
      (1 : Qp).half (some (1 : Qp).half) js (fun i' => iprop(⌜i' = x⌝)) c2 s2 J bm Qc Qo Qr
      hdd hmo hc1 hc2)
    $$ [$Hpkg $Hss $HM $Hsm $Hheld $Hbp $HopD $Hstep $Hnf]
    as %be %err ⟨HM, Hsm, Hpost⟩
  imodintro
  iapply HΦ
  iframe Hnc HM Hsm
  iexists D, js, x
  iframe Himg Hpost

end osbCaller

/-! ### Part 2: `DataBorn` at-rest bridge (`snapDirRawM → snapDirRawE`) and live `.run` crash over `snapDirKeepEL` -/

section bornBridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Unconditional bridge from `snapCrash.snapDirRawM` (old `M`/`F` split) to `snapEntry.snapDirRawE`
(`snapDirBodyE emp (rootsIs R)`)** (I-S; allows `DataBorn`'s `RestDB` arms to read `snapDirRawE` directly). -/
theorem snapDirRawM_to_snapDirRawE (R : Roots) (sd : GoString) (γd : GName)
    (img : w64 → Data → IProp GF) (Rm : w64 → IProp GF)
    (M : GMap w64 Data) (E : GMap w64 Unit) (L : GooseLocalGS GF) :
    snapCrash.snapDirRawM (hG := ⟨G, L⟩) R sd γd img Rm M E ⊢
      snapDirRawE (hG := ⟨G, L⟩) R sd γd img Rm := by
  iintro H
  ihave Hraw : snapCrash.snapDirRaw (hG := ⟨G, L⟩) R sd γd img Rm $$ [H]
  · iapply (snapCrash.snapDirRaw_iff_M (hG := ⟨G, L⟩) R sd γd img Rm).2
    iexists M, E; iexact H
  iunfold snapCrash.snapDirRaw at Hraw
  iunfold snapDirRawE
  icases Hraw with ⟨%J, %h, Hdir, Htouch, Hbody⟩
  iexists J, h
  iframe Hdir Htouch
  iapply bodyG_to_snapDirBodyE (hG := ⟨G, L⟩) $$ Hbody

/-- **Live `.run` born-store snapshot-directory crash over `snapDirKeepEL` + `rmRunB0`** (I-S, I-B, D64):
crashes `snapDirKeepEL ... (rmRunB0 γf γrm WLb)` directly into settled at-rest
`snapDirBodyE iprop(emp) (rootsIs R)` at `L'` (with `rmRunB0` preserved/weakened to any `Rm'` via `HRm'`,
e.g. `bornRmD` after reading `bornFloor` and `WLb`). -/
theorem dataRunBE_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dl : List Ino)
    (tt : Bool) (V' : Hist) (hV : V'.2 = []) (R : Roots) (J : Ino) (sd : GoString)
    (γd γf γrm : GName) (img img' : w64 → Data → IProp GF) (WLb : Nat → IProp GF)
    (Rm' : w64 → IProp GF)
    (hJ : lookupH R V' sd = some (.dir J))
    (huniq : ∀ j1 b1 j2 b2 n, V'.now.entry j1 b1 = some n → V'.now.entry j2 b2 = some n →
      j1 = j2 ∧ b1 = b2)
    (hDl : ∀ x ∈ Dl, ∀ k : w64, V'.now.entry J (snap.snapDBName k) ≠ some (.file x)) :
    ⊢ £ 1 -∗
      snapDirKeepEL (hG := ⟨G, L⟩) sd γd img (rmRunB0 γf γrm WLb) -∗
      crashed (hC := L.goose_crashGS) -∗
      keptJ (hG := ⟨G, L⟩) R sd J -∗ osSharedInv (L := L) R -∗
      □ (∀ k D, img k D -∗ img' k D) -∗
      □ (∀ k, rmRunB0 γf γrm WLb k -∗ Rm' k) -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) Dl tt V' -∗
      (∀ U : GMap w64 Unit, [∗map] k ↦ _x ∈ U, slotR (hG := ⟨G, L'⟩) R sd J V' k) ={⊤}=∗
      ∃ (D' : List Ino) (E U : GMap w64 Unit),
        crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) (D' ++ Dl) tt V' ∗
        snapDirBodyE (hG := ⟨G, L'⟩) iprop(emp) (rootsIs R) sd γd img' Rm' ∗
        ([∗map] k ↦ _x ∈ U,
          (⌜V'.now.entry J (snap.snapDBName k) = none⌝ ∗ (⌜E !! k ≠ none⌝ -∗ Rm' k)) ∨
          (∃ (x : Ino) (D : Data), ⌜V'.now.entry J (snap.snapDBName k) = some (.file x)⌝ ∗
            □ img' k D)) :=
  snapDirKeepEL_crash Q L L' Dl tt V' hV R J sd γd img img' (rmRunB0 γf γrm WLb) Rm' hJ huniq hDl

end bornBridge

end snapEntry
end EtcdGrove
end Perennial
